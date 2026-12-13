# LOG_USING_RXINFER=false julia --project=<this folder> -t 1 hmm.jl data K T seed
# LOG_USING_RXINFER=false julia --project=<this folder> -t 1 hmm.jl time K T seed
#
# A hidden Markov model with K hidden states, K symbols and T steps, with known parameters.
#
# `data` draws p0, Tr, Em and T symbols with StableRNG(seed), writes them to `data/model-K<K>-s<seed>.txt`
# and `data/obs-K<K>-T<T>-s<seed>.txt`, writes the forward-backward posterior of each x_t to
# `data/fb-K<K>-T<T>-s<seed>.txt`, and checks one RxInfer run against it.
#
# `time` reads those three files, makes 2 warm-up calls and 15 sample calls of `infer`, and prints a header
# line and two lines: the span `infer` from before the call to its return, and the span `inference` from
# `BeforeInferenceEvent` to `AfterInferenceEvent`. Each line holds the least time, the time at the position
# (k - 1) ÷ 2 in increasing order and the greatest time of the k samples, in nanoseconds.
#
# Each RxInfer run uses `session = nothing` and `limit_stack_depth = 500`, and its posteriors are checked
# against the forward-backward file within 1e-14 on each entry, outside the clock. The script stops with an
# error when LOG_USING_RXINFER is not `false`, when the default thread pool of Julia holds more than one
# thread, when the two inference callbacks do not both fire inside the call, and when a check fails.

get(ENV, "LOG_USING_RXINFER", "") == "false" ||
    error("set LOG_USING_RXINFER=false: `using RxInfer` sends a usage event by default")

using RxInfer, StableRNGs

const DATA = joinpath(@__DIR__, "data")
const BOUND = 1.0e-14
const WARMUPS = 2
const SAMPLES = 15

positive_row(rng, k) = (r = rand(rng, k) .+ 0.1; r ./ sum(r))

# p0, Tr with Tr[i, j] = p(x' = j | x = i), Em with Em[i, o] = p(y = o | x = i), and T symbols in 1:K.
function draw(rng, k, steps)
    p0 = positive_row(rng, k)
    tr = permutedims(reduce(hcat, [positive_row(rng, k) for _ in 1:k]))
    em = permutedims(reduce(hcat, [positive_row(rng, k) for _ in 1:k]))
    xs = Vector{Int}(undef, steps)
    ys = Vector{Int}(undef, steps)
    pick(rng, p) = something(findfirst(>=(rand(rng)), cumsum(p)), length(p))
    xs[1] = pick(rng, p0)
    for t in 1:steps
        t > 1 && (xs[t] = pick(rng, tr[xs[t - 1], :]))
        ys[t] = pick(rng, em[xs[t], :])
    end
    return p0, tr, em, ys
end

line(v) = join(repr.(v), ' ')
model_path(k, seed) = joinpath(DATA, "model-K$k-s$seed.txt")
obs_path(k, steps, seed) = joinpath(DATA, "obs-K$k-T$steps-s$seed.txt")
fb_path(k, steps, seed) = joinpath(DATA, "fb-K$k-T$steps-s$seed.txt")

# K on line 1, p0 on line 2, the K rows of Tr, then the K rows of Em.
function write_model(path, p0, tr, em)
    open(path, "w") do io
        println(io, length(p0))
        println(io, line(p0))
        foreach(i -> println(io, line(tr[i, :])), axes(tr, 1))
        foreach(i -> println(io, line(em[i, :])), axes(em, 1))
    end
end

# T on line 1, the T symbols from 0 to K - 1 on line 2.
function write_obs(path, ys)
    open(path, "w") do io
        println(io, length(ys))
        println(io, join(ys .- 1, ' '))
    end
end

# One line of K entries for each x_t.
function write_posteriors(path, rows)
    open(path, "w") do io
        foreach(r -> println(io, line(r)), rows)
    end
end

floats(text) = parse.(Float64, split(text, ' '))

function read_model(path)
    lines = readlines(path)
    k = parse(Int, lines[1])
    length(lines) == 2 + 2k || error("$path: $(length(lines)) lines, expected $(2 + 2k)")
    p0 = floats(lines[2])
    tr = permutedims(reduce(hcat, floats.(lines[3:(2 + k)])))
    em = permutedims(reduce(hcat, floats.(lines[(3 + k):(2 + 2k)])))
    return p0, tr, em
end

function read_obs(path)
    lines = readlines(path)
    length(lines) == 2 || error("$path: $(length(lines)) lines, expected 2")
    ys = parse.(Int, split(lines[2], ' ')) .+ 1
    length(ys) == parse(Int, lines[1]) || error("$path: $(length(ys)) symbols, expected $(lines[1])")
    return ys
end

read_posteriors(path) = [floats(l) for l in readlines(path)]

@model function hmm(y, A, B, p0)
    x[1] ~ Categorical(p0)
    y[1] ~ DiscreteTransition(x[1], B)
    for t in 2:length(y)
        x[t] ~ DiscreteTransition(x[t - 1], A)
        y[t] ~ DiscreteTransition(x[t], B)
    end
end

# The time of the whole `infer` call, the time from BeforeInferenceEvent to AfterInferenceEvent, and the
# posterior of each x_t.
function rxinfer_call(p0, tr, em, ys)
    k = length(p0)
    onehot(o) = (v = zeros(k); v[o] = 1.0; v)
    data = (y = onehot.(ys),)
    model = hmm(A = permutedims(tr), B = permutedims(em), p0 = p0)
    before = Ref{UInt64}(0)
    after = Ref{UInt64}(0)
    callbacks = (
        before_inference = _ -> (before[] = time_ns()),
        after_inference = _ -> (after[] = time_ns()),
    )
    start = time_ns()
    result = infer(
        model = model,
        data = data,
        options = (limit_stack_depth = 500,),
        callbacks = callbacks,
        session = nothing,
    )
    stop = time_ns()
    start <= before[] <= after[] <= stop ||
        error("the inference callbacks did not bound a span inside the call: start $start, before $(before[]), after $(after[]), stop $stop")
    posteriors = [collect(probvec(q)) for q in result.posteriors[:x]]
    return stop - start, after[] - before[], posteriors
end

function forward_backward(p0, tr, em, ys)
    steps = length(ys)
    alpha = Vector{Vector{Float64}}(undef, steps)
    beta = Vector{Vector{Float64}}(undef, steps)
    a = p0 .* em[:, ys[1]]
    alpha[1] = a ./ sum(a)
    for t in 2:steps
        a = (permutedims(tr) * alpha[t - 1]) .* em[:, ys[t]]
        alpha[t] = a ./ sum(a)
    end
    beta[steps] = fill(1.0 / length(p0), length(p0))
    for t in (steps - 1):-1:1
        b = tr * (em[:, ys[t + 1]] .* beta[t + 1])
        beta[t] = b ./ sum(b)
    end
    return [(g = alpha[t] .* beta[t]; g ./ sum(g)) for t in 1:steps]
end

# The largest absolute difference of two lists of posteriors of one shape.
function max_diff(a, b)
    length(a) == length(b) || error("$(length(a)) posteriors against $(length(b))")
    all(length(x) == length(y) for (x, y) in zip(a, b)) || error("a posterior length differs")
    return maximum(maximum(abs.(x .- y)) for (x, y) in zip(a, b))
end

function check(rx, fb, what)
    d = max_diff(rx, fb)
    d <= BOUND || error("$what: max |rxinfer - fb| = $d is above $BOUND")
    return d
end

order_statistics(times) = (s = sort(times); (first(s), s[(length(s) - 1) ÷ 2 + 1], last(s)))

function data_mode(k, steps, seed)
    mkpath(DATA)
    p0, tr, em, ys = draw(StableRNG(seed), k, steps)
    write_model(model_path(k, seed), p0, tr, em)
    write_obs(obs_path(k, steps, seed), ys)
    fb = forward_backward(p0, tr, em, ys)
    write_posteriors(fb_path(k, steps, seed), fb)
    _, _, rx = rxinfer_call(p0, tr, em, ys)
    d = check(rx, fb, "K=$k T=$steps seed=$seed")
    println("data K=$k T=$steps seed=$seed: RxInfer $(pkgversion(RxInfer)), max |rxinfer - fb| = $d")
end

function time_mode(k, steps, seed)
    p0, tr, em = read_model(model_path(k, seed))
    ys = read_obs(obs_path(k, steps, seed))
    fb = read_posteriors(fb_path(k, steps, seed))
    length(p0) == k || error("the model file holds K = $(length(p0)), expected $k")
    length(ys) == steps || error("the obs file holds T = $(length(ys)), expected $steps")
    calls = Vector{UInt64}()
    spans = Vector{UInt64}()
    for i in 1:(WARMUPS + SAMPLES)
        call, span, rx = rxinfer_call(p0, tr, em, ys)
        check(rx, fb, "K=$k T=$steps seed=$seed, call $i")
        if i > WARMUPS
            push!(calls, call)
            push!(spans, span)
        end
    end
    version = pkgversion(RxInfer)
    println(join(["engine", "K", "T", "seed", "span", "warmups", "samples", "min_ns", "median_ns", "max_ns"], '\t'))
    for (name, times) in (("infer", calls), ("inference", spans))
        lo, mid, hi = order_statistics(times)
        println(join(["rxinfer-$version", k, steps, seed, name, WARMUPS, SAMPLES, lo, mid, hi], '\t'))
    end
end

function main(args)
    length(args) == 4 || error("usage: hmm.jl data|time K T seed, observed $(length(args)) argument(s)")
    Threads.nthreads(:default) == 1 ||
        error("run with `julia -t 1`, observed $(Threads.nthreads(:default)) threads in the default pool")
    mode = args[1]
    k, steps, seed = parse.(Int, args[2:4])
    if mode == "data"
        data_mode(k, steps, seed)
    elseif mode == "time"
        time_mode(k, steps, seed)
    else
        error("the mode is `data` or `time`, observed $mode")
    end
end

main(ARGS)
