//! Factor graphs: variables, factors, scopes and tables, with the tree test on the incidence graph, the identifiers of the messages of a graph, the index `Incidence` of the factors of each variable with the messages that a rule and a belief read, the schedule of a tree by levels, and the hidden Markov model `HmmModel` with the graph `HmmModel::to_graph` of the model over a list of symbols.

use std::collections::{TryReserveError, VecDeque};
use std::fmt;

use thiserror::Error;

/// The identifier of a variable of a factor graph: its position in the list of cardinalities.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VarId(usize);

impl VarId {
    /// The position of the variable in the list of cardinalities of the graph that gave the identifier.
    pub fn index(self) -> usize {
        self.0
    }
}

/// The identifier of a factor of a factor graph: its position in the list of factors.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FactorId(usize);

impl FactorId {
    /// The position of the factor in the list of factors of the graph that gave the identifier.
    pub fn index(self) -> usize {
        self.0
    }
}

/// The reason for which `FactorGraph::new` or `FactorGraph::with_table` rejects its input, for which `FactorGraph::incidence`, `FactorGraph::is_tree`, `FactorGraph::inputs` or `FactorGraph::belief_inputs` builds no index, or for which `levels`, or `ReactiveScheduler` of `tendrel-engine`, does not reserve a list of a schedule.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum GraphError {
    /// The graph of `FactorGraph::with_table` has no factor at position `factor`.
    #[error("the graph has no factor {factor}")]
    UnknownFactor { factor: usize },
    /// The scope of the factor at position `factor` names `variable`, and the graph has no variable at that position.
    #[error("factor {factor} names the unknown variable {variable}")]
    UnknownVariable { factor: usize, variable: usize },
    /// The scope of the factor at position `factor` names `variable` more than once.
    #[error("factor {factor} names the variable {variable} more than once")]
    RepeatedVariable { factor: usize, variable: usize },
    /// The product of the cardinalities of the scope of the factor at position `factor` overflows `usize`, and no cardinality of the scope is 0.
    #[error("the table size of factor {factor} overflows usize")]
    TableSizeOverflow { factor: usize },
    /// The table of the factor at position `factor` holds `found` entries, and its table size is `expected`.
    #[error("factor {factor} has a table of {found} entries, expected {expected}")]
    TableLength {
        factor: usize,
        expected: usize,
        found: usize,
    },
    /// The reservation of the list that `list` names failed with `source`, where `count` is the length of that list with the entries that the reservation is for. With the `list` value `"index"`, the list is a list of the index of `FactorGraph::incidence`: the list with one entry for each variable of the graph, where `count` is the count of the variables, or the list of the factors of one variable, where `count` is its length plus 1. With `"tree test"`, the list is the list of the tree test of `FactorGraph::incidence`, and `count` is the count of the variables plus the count of the factors of the graph. With `"schedule"`, the list is a list of `levels`, or of `ReactiveScheduler` of `tendrel-engine`, and `count` is the whole length of a list that is reserved once, the length plus 1 of a list that grows by one entry, and the length plus 2 of the list of the message identifiers, which grows by the two messages of a pair of a factor and a variable.
    #[error("no memory for the {list} list of {count} entries")]
    Allocation {
        list: &'static str,
        count: usize,
        #[source]
        source: TryReserveError,
    },
}

/// A factor graph with table entries of type `R`. Each variable has a cardinality, the number of its values. Each factor has a scope, a list of distinct variable positions, and a table in row-major order of the scope: the last variable of the scope changes fastest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactorGraph<R> {
    cardinalities: Vec<usize>,
    scopes: Vec<Vec<usize>>,
    tables: Vec<Vec<R>>,
}

impl<R> FactorGraph<R> {
    /// Builds a graph from one cardinality for each variable and one pair of a scope and a table for each factor. The table size of a factor is 0 when a variable of its scope has the cardinality 0, and the product of the cardinalities of its scope in other cases, which is 1 for an empty scope. The checks run for each factor in order, and the first failure returns. For one factor the order is: each scope position in order, where a position fails with `UnknownVariable` or with `RepeatedVariable`; then `TableSizeOverflow`; then `TableLength`.
    pub fn new(
        cardinalities: Vec<usize>,
        factors: Vec<(Vec<usize>, Vec<R>)>,
    ) -> Result<Self, GraphError> {
        let mut scopes = Vec::with_capacity(factors.len());
        let mut tables = Vec::with_capacity(factors.len());
        for (factor, (scope, table)) in factors.into_iter().enumerate() {
            let mut product: Option<usize> = Some(1);
            let mut has_zero = false;
            for (position, &variable) in scope.iter().enumerate() {
                let cardinality = *cardinalities
                    .get(variable)
                    .ok_or(GraphError::UnknownVariable { factor, variable })?;
                if scope[..position].contains(&variable) {
                    return Err(GraphError::RepeatedVariable { factor, variable });
                }
                has_zero = has_zero || cardinality == 0;
                product = product.and_then(|size| size.checked_mul(cardinality));
            }
            let expected = if has_zero {
                0
            } else {
                product.ok_or(GraphError::TableSizeOverflow { factor })?
            };
            if table.len() != expected {
                return Err(GraphError::TableLength {
                    factor,
                    expected,
                    found: table.len(),
                });
            }
            scopes.push(scope);
            tables.push(table);
        }
        Ok(Self {
            cardinalities,
            scopes,
            tables,
        })
    }

    /// A copy of the graph in which `factor` has the table `table`, with each other cardinality, scope and table of the graph. It returns `UnknownFactor` when the graph has no factor at the position of `factor`, and `TableLength` when the length of `table` is not the length of the table of `factor`, in that order.
    pub fn with_table(&self, factor: FactorId, table: Vec<R>) -> Result<Self, GraphError>
    where
        R: Clone,
    {
        let old = self
            .tables
            .get(factor.0)
            .ok_or(GraphError::UnknownFactor { factor: factor.0 })?;
        if table.len() != old.len() {
            return Err(GraphError::TableLength {
                factor: factor.0,
                expected: old.len(),
                found: table.len(),
            });
        }
        let mut tables = self.tables.clone();
        tables[factor.0] = table;
        Ok(Self {
            cardinalities: self.cardinalities.clone(),
            scopes: self.scopes.clone(),
            tables,
        })
    }

    /// The identifiers of the variables of the graph, in the order of their positions.
    pub fn variables(&self) -> impl Iterator<Item = VarId> {
        (0..self.cardinalities.len()).map(VarId)
    }

    /// The identifiers of the factors of the graph, in the order of their positions.
    pub fn factors(&self) -> impl Iterator<Item = FactorId> {
        (0..self.scopes.len()).map(FactorId)
    }

    /// The cardinality of each variable, in the order of the variable positions.
    pub fn cardinalities(&self) -> &[usize] {
        &self.cardinalities
    }

    /// The number of factors of the graph.
    pub fn factor_count(&self) -> usize {
        self.scopes.len()
    }

    /// The scope of `factor` as a list of variable positions, or `None` when the graph has no factor at the position of `factor`.
    pub fn scope(&self, factor: FactorId) -> Option<&[usize]> {
        self.scopes.get(factor.0).map(Vec::as_slice)
    }

    /// The table of `factor` in row-major order of its scope, or `None` when the graph has no factor at the position of `factor`.
    pub fn table(&self, factor: FactorId) -> Option<&[R]> {
        self.tables.get(factor.0).map(Vec::as_slice)
    }

    /// The scope of `factor` as a list of variable positions and its table in row-major order of that scope, as one pair, or `None` when the graph has no factor at the position of `factor`.
    pub fn factor(&self, factor: FactorId) -> Option<(&[usize], &[R])> {
        let scope = self.scopes.get(factor.0)?;
        let table = self.tables.get(factor.0)?;
        Some((scope, table))
    }

    /// The identifier of each factor of the graph with the scope of that factor as a list of variable positions, in the order of the factor positions.
    pub fn scopes(&self) -> impl Iterator<Item = (FactorId, &[usize])> {
        self.scopes
            .iter()
            .enumerate()
            .map(|(position, scope)| (FactorId(position), scope.as_slice()))
    }

    /// The table entry of `factor` at `assignment`, which holds one value for each variable of the graph in the order of the variable positions. The result is `None` when the graph has no factor at the position of `factor`, when the length of `assignment` is not the number of variables of the graph, and when the value of a variable of the graph, in the scope of `factor` or not, is not below its cardinality.
    pub fn entry(&self, factor: FactorId, assignment: &[usize]) -> Option<&R> {
        let scope = self.scopes.get(factor.0)?;
        let table = self.tables.get(factor.0)?;
        if assignment.len() != self.cardinalities.len() {
            return None;
        }
        if assignment
            .iter()
            .zip(&self.cardinalities)
            .any(|(value, cardinality)| value >= cardinality)
        {
            return None;
        }
        let mut index: usize = 0;
        for &variable in scope {
            index = index * self.cardinalities[variable] + assignment[variable];
        }
        table.get(index)
    }

    /// The index of the graph: for each variable, the identifier of each factor whose scope holds it, from one pass over the scopes, and the result of the tree test on the incidence graph. The result is `Ok` of the index, or `Err(Allocation)` with the first reservation that fails. The checks run in the order: `Allocation` with the list `"index"` for the list with one entry for each variable of the graph; `Allocation` with the list `"index"` for the list of the factors of a variable, at each entry that the pass over the scopes adds to it; then `Allocation` with the list `"tree test"` for the list of the tree test, which has one entry for each variable and one for each factor of the graph. The tree test reserves that list when the edge count of the incidence graph is its node count minus 1.
    pub fn incidence(&self) -> Result<Incidence, GraphError> {
        let variable_count = self.cardinalities.len();
        let mut factors_at: Vec<Vec<FactorId>> = Vec::new();
        reserved(
            "index",
            variable_count,
            factors_at.try_reserve_exact(variable_count),
        )?;
        factors_at.resize_with(variable_count, Vec::new);
        for (position, scope) in self.scopes.iter().enumerate() {
            for &at in scope {
                // In bounds: `FactorGraph::new` accepts a scope only when the graph has a variable at each position that it names.
                let factors = &mut factors_at[at];
                reserved("index", factors.len() + 1, factors.try_reserve(1))?;
                factors.push(FactorId(position));
            }
        }
        Ok(Incidence {
            factors_at,
            tree: self.tree_test()?,
        })
    }

    /// Whether the incidence graph is a tree: `Ok` of the value of `is_tree()` of the index of `incidence()`, or the `Err` of `incidence()`. The incidence graph has one node for each variable, one node for each factor, and one edge for each pair of a factor and a variable of its scope. The value is `true` exactly when the incidence graph has one or more nodes, is connected, and has an edge count of its node count minus 1.
    pub fn is_tree(&self) -> Result<bool, GraphError> {
        Ok(self.incidence()?.is_tree())
    }

    /// The tree test on the incidence graph. When the edge count of the incidence graph is not its node count minus 1, the result is `Ok(false)`. In other cases it reserves a list of one entry for each node, and the result is `Allocation` with the list `"tree test"` and the node count when that reservation fails, and else `Ok` of whether the incidence graph is connected.
    fn tree_test(&self) -> Result<bool, GraphError> {
        let variable_count = self.cardinalities.len();
        let node_count = variable_count + self.scopes.len();
        let edge_count: usize = self.scopes.iter().map(Vec::len).sum();
        if edge_count + 1 != node_count {
            return Ok(false);
        }
        let mut parent: Vec<usize> = Vec::new();
        reserved(
            "tree test",
            node_count,
            parent.try_reserve_exact(node_count),
        )?;
        parent.extend(0..node_count);
        let mut component_count = node_count;
        for (factor, scope) in self.scopes.iter().enumerate() {
            for &variable in scope {
                let a = find_root(&mut parent, variable_count + factor);
                let b = find_root(&mut parent, variable);
                if a != b {
                    parent[a] = b;
                    component_count -= 1;
                }
            }
        }
        Ok(component_count == 1)
    }

    /// The messages that the rule of `message` reads: `Ok` of the value of `Incidence::inputs` of the index of `incidence()` on this graph, or the `Err` of `incidence()`. For a message from a variable to a factor, they are the messages to that variable from each other factor with the variable in its scope, in the order of the factor positions. For a message from a factor to a variable, they are the messages to that factor from each other variable of its scope, in the order of the scope. The value is `None` when the graph has no variable at the position of the variable of `message`, when it has no factor at the position of the factor of `message`, and when the scope of that factor does not hold that variable.
    pub fn inputs(&self, message: MessageId) -> Result<Option<Vec<MessageId>>, GraphError> {
        Ok(self.incidence()?.inputs(self, message))
    }

    /// The messages that the belief of `variable` reads: `Ok` of the value of `Incidence::belief_inputs` of the index of `incidence()`, or the `Err` of `incidence()`. They are the message to `variable` from each factor with `variable` in its scope, in the order of the factor positions. The value is `None` when the graph has no variable at the position of `variable`.
    pub fn belief_inputs(&self, variable: VarId) -> Result<Option<Vec<MessageId>>, GraphError> {
        Ok(self.incidence()?.belief_inputs(variable))
    }
}

/// The index that `FactorGraph::incidence` builds: for each variable of a graph, the identifier of each factor whose scope holds it, in the order of the factor positions, and the result of the tree test of that graph. The results that the docstrings of its methods state are for the graph that built the index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Incidence {
    factors_at: Vec<Vec<FactorId>>,
    tree: bool,
}

impl Incidence {
    /// The result of the tree test on the incidence graph, which `FactorGraph::is_tree` states.
    pub fn is_tree(&self) -> bool {
        self.tree
    }

    /// The identifier of each factor whose scope holds `variable`, in the order of the factor positions, or `None` when the graph has no variable at the position of `variable`.
    pub fn factors_of(&self, variable: VarId) -> Option<&[FactorId]> {
        self.factors_at.get(variable.0).map(Vec::as_slice)
    }

    /// The messages that the rule of `message` reads, where `graph` is the graph that built the index. For a message from a variable to a factor, they are the messages to that variable from each other factor of `factors_of`, in that order. For a message from a factor to a variable, they are the messages to that factor from each other variable of its scope, in the order of the scope. The result is `None` when the graph has no variable at the position of the variable of `message`, when it has no factor at the position of the factor of `message`, and when the scope of that factor does not hold that variable.
    pub fn inputs<R>(&self, graph: &FactorGraph<R>, message: MessageId) -> Option<Vec<MessageId>> {
        let (variable, factor) = match message {
            MessageId::VariableToFactor { variable, factor }
            | MessageId::FactorToVariable { factor, variable } => (variable, factor),
        };
        let factors = self.factors_of(variable)?;
        let scope = graph.scopes.get(factor.0)?;
        if !scope.contains(&variable.0) {
            return None;
        }
        let inputs = match message {
            MessageId::VariableToFactor { .. } => factors
                .iter()
                .filter(|&&other| other != factor)
                .map(|&other| MessageId::FactorToVariable {
                    factor: other,
                    variable,
                })
                .collect(),
            MessageId::FactorToVariable { .. } => scope
                .iter()
                .filter(|&&other| other != variable.0)
                .map(|&other| MessageId::VariableToFactor {
                    variable: VarId(other),
                    factor,
                })
                .collect(),
        };
        Some(inputs)
    }

    /// The messages that the belief of `variable` reads: the message to `variable` from each factor of `factors_of`, in that order. The result is `None` when the graph has no variable at the position of `variable`.
    pub fn belief_inputs(&self, variable: VarId) -> Option<Vec<MessageId>> {
        let factors = self.factors_of(variable)?;
        Some(
            factors
                .iter()
                .map(|&factor| MessageId::FactorToVariable { factor, variable })
                .collect(),
        )
    }
}

/// The identifier of a message of a factor graph. The order of two identifiers is: a message from a variable is before a message from a factor; two messages from a variable are in the order of the variable and then of the factor; two messages from a factor are in the order of the factor and then of the variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MessageId {
    /// The message from `variable` to `factor`.
    VariableToFactor { variable: VarId, factor: FactorId },
    /// The message from `factor` to `variable`.
    FactorToVariable { factor: FactorId, variable: VarId },
}

impl fmt::Display for MessageId {
    /// Writes `v{variable}→f{factor}` for a message from a variable and `f{factor}→v{variable}` for a message from a factor, with the two positions.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::VariableToFactor { variable, factor } => {
                write!(f, "v{}→f{}", variable.0, factor.0)
            }
            Self::FactorToVariable { factor, variable } => {
                write!(f, "f{}→v{}", factor.0, variable.0)
            }
        }
    }
}

/// A list of levels. Each level is a list of message identifiers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Schedule {
    levels: Vec<Vec<MessageId>>,
}

impl Schedule {
    /// The schedule that holds `levels` as given. It makes no check of the identifiers and no check of their order.
    pub fn from_levels(levels: Vec<Vec<MessageId>>) -> Self {
        Self { levels }
    }

    /// The levels of the schedule, in order.
    pub fn levels(&self) -> &[Vec<MessageId>] {
        &self.levels
    }

    /// The sum of the lengths of the levels.
    pub fn message_count(&self) -> usize {
        self.levels.iter().map(Vec::len).sum()
    }
}

/// The reason for which a graph, or a graph with a list of changed factors, has no schedule by levels.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ScheduleError {
    /// `is_tree()` of the graph is `Ok(false)`.
    #[error("the incidence graph is not a tree")]
    NotATree,
    /// The list of changed factors of a scheduler names the position `factor`, and the graph has no factor at that position.
    #[error("the graph has no factor {factor}")]
    UnknownFactor { factor: usize },
    /// `is_tree()` of the graph returned this error, or it is `Allocation` with the list `"schedule"`, for a list of the schedule that `levels` or a scheduler did not reserve.
    #[error("the index of the graph or a list of the schedule was not built")]
    Graph(#[from] GraphError),
}

/// The schedule of `graph` by levels, or `Graph` when `is_tree()` of the graph is an `Err`, or `NotATree` when it is `Ok(false)`, or else `Graph` of `Allocation` with the list `"schedule"` and the first reservation of a list of the schedule that fails. The schedule holds two messages for each pair of a factor and a variable of its scope: one from the variable to the factor, and one from the factor to the variable. The level of a message is 0 when the list that `FactorGraph::inputs` returns for it as `Ok(Some(_))` is empty, and 1 plus the highest level of the messages of that list in other cases. The levels are in order from level 0, and the messages of one level are in the order of `MessageId`.
pub fn levels<R>(graph: &FactorGraph<R>) -> Result<Schedule, ScheduleError> {
    if !graph.is_tree()? {
        return Err(ScheduleError::NotATree);
    }
    let factor_count = graph.scopes.len();
    let variable_count = graph.cardinalities.len();
    // An edge is a pair of a factor and a place of its scope. `first_edge[f]` is the number of the edge at place 0 of factor `f`. Message `2 * e` goes from the variable of edge `e` to its factor, and message `2 * e + 1` goes the other way.
    let mut first_edge: Vec<usize> = Vec::new();
    reserved(
        "schedule",
        factor_count,
        first_edge.try_reserve_exact(factor_count),
    )?;
    let mut edges_at: Vec<Vec<usize>> = Vec::new();
    reserved(
        "schedule",
        variable_count,
        edges_at.try_reserve_exact(variable_count),
    )?;
    edges_at.resize_with(variable_count, Vec::new);
    let mut ids: Vec<MessageId> = Vec::new();
    for (position, scope) in graph.scopes.iter().enumerate() {
        first_edge.push(ids.len() / 2);
        for &at in scope {
            let (variable, factor) = (VarId(at), FactorId(position));
            // In bounds: `FactorGraph::new` accepts a scope only when the graph has a variable at each position that it names.
            let edges = &mut edges_at[at];
            reserved("schedule", edges.len() + 1, edges.try_reserve(1))?;
            edges.push(ids.len() / 2);
            reserved("schedule", ids.len() + 2, ids.try_reserve(2))?;
            ids.push(MessageId::VariableToFactor { variable, factor });
            ids.push(MessageId::FactorToVariable { factor, variable });
        }
    }
    let message_count = ids.len();
    // `readers[m]` holds each message whose rule reads message `m`, and `unread[m]` is the count of the inputs of message `m` that have no level yet.
    let mut readers: Vec<Vec<usize>> = Vec::new();
    reserved(
        "schedule",
        message_count,
        readers.try_reserve_exact(message_count),
    )?;
    readers.resize_with(message_count, Vec::new);
    let mut unread: Vec<usize> = Vec::new();
    reserved(
        "schedule",
        message_count,
        unread.try_reserve_exact(message_count),
    )?;
    unread.resize(message_count, 0);
    for (position, scope) in graph.scopes.iter().enumerate() {
        for (place, &at) in scope.iter().enumerate() {
            let edge = first_edge[position] + place;
            for &other in edges_at[at].iter().filter(|&&other| other != edge) {
                let read_by = &mut readers[2 * other + 1];
                reserved("schedule", read_by.len() + 1, read_by.try_reserve(1))?;
                read_by.push(2 * edge);
                unread[2 * edge] += 1;
            }
            for other in (first_edge[position]..first_edge[position] + scope.len())
                .filter(|&other| other != edge)
            {
                let read_by = &mut readers[2 * other];
                reserved("schedule", read_by.len() + 1, read_by.try_reserve(1))?;
                read_by.push(2 * edge + 1);
                unread[2 * edge + 1] += 1;
            }
        }
    }
    let mut level_of: Vec<usize> = Vec::new();
    reserved(
        "schedule",
        message_count,
        level_of.try_reserve_exact(message_count),
    )?;
    level_of.resize(message_count, 0);
    let mut ready: VecDeque<usize> = VecDeque::new();
    for message in (0..message_count).filter(|&message| unread[message] == 0) {
        reserved("schedule", ready.len() + 1, ready.try_reserve(1))?;
        ready.push_back(message);
    }
    let mut placed: Vec<(usize, MessageId)> = Vec::new();
    reserved(
        "schedule",
        message_count,
        placed.try_reserve_exact(message_count),
    )?;
    while let Some(message) = ready.pop_front() {
        placed.push((level_of[message], ids[message]));
        for &reader in &readers[message] {
            level_of[reader] = level_of[reader].max(level_of[message] + 1);
            unread[reader] -= 1;
            if unread[reader] == 0 {
                reserved("schedule", ready.len() + 1, ready.try_reserve(1))?;
                ready.push_back(reader);
            }
        }
    }
    assert_eq!(
        placed.len(),
        message_count,
        "invariant: each message of a graph whose `is_tree()` is `Ok(true)` gets a level"
    );
    placed.sort_unstable();
    let mut out: Vec<Vec<MessageId>> = Vec::new();
    for (level, id) in placed {
        if level == out.len() {
            reserved("schedule", out.len() + 1, out.try_reserve(1))?;
            out.push(Vec::new());
        }
        // In bounds: the list is in the order of the level, each level from 0 to the highest one holds a message, and so `level` is the position of the last list of `out`.
        let messages = &mut out[level];
        reserved("schedule", messages.len() + 1, messages.try_reserve(1))?;
        messages.push(id);
    }
    Ok(Schedule { levels: out })
}

/// The reason for which `HmmModel::new` builds no model, or `HmmModel::to_graph` builds no graph.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum HmmError {
    /// The table `table` holds `found` entries, and its size is `expected`.
    #[error("the table {table} holds {found} entries, and its size is {expected}")]
    TableLength {
        table: &'static str,
        expected: usize,
        found: usize,
    },
    /// The size of the table `table` overflows `usize`.
    #[error("the size of the table {table} overflows usize")]
    TableSizeOverflow { table: &'static str },
    /// The list of symbols of `HmmModel::to_graph` is empty.
    #[error("the list of symbols is empty")]
    NoSymbols,
    /// The symbol `symbol` at the position `index` of the list of `HmmModel::to_graph` is not below `symbols`, the symbol count of the model.
    #[error("the symbol {symbol} at the position {index} is not below {symbols}")]
    Symbol {
        index: usize,
        symbol: usize,
        symbols: usize,
    },
}

/// A hidden Markov model with `states` hidden states and `symbols` observation symbols, with table entries of type `P`: the start vector of `states` entries, the transition in row-major order of (state, next state), and the emission in row-major order of (state, symbol). Entry `i * states + j` of the transition is the weight of `j` after `i`, and entry `i * symbols + o` of the emission is the weight of `o` at `i`. The input space is the tables in which each entry is not negative, and in which the start vector, each row of the transition and each row of the emission sum to one. `new` checks no entry, and outside that space the beliefs of a run are those of the graph of `to_graph` with these tables. `FilterModel` of `tendrel-host` holds a transition and an emission in these two layouts with a prior that is one transition before its first observation, where the start vector is at the step of the first symbol.
#[derive(Debug, Clone, PartialEq)]
pub struct HmmModel<P> {
    states: usize,
    symbols: usize,
    start: Vec<P>,
    transition: Vec<P>,
    emission: Vec<P>,
}

impl<P> HmmModel<P> {
    /// The model with these tables, or the first failure in the order: `TableLength` of `start` against `states`; `TableSizeOverflow` or `TableLength` of `transition` against `states * states`; `TableSizeOverflow` or `TableLength` of `emission` against `states * symbols`. No entry is checked, and a count of 0 is accepted for `states` and for `symbols`.
    pub fn new(
        states: usize,
        symbols: usize,
        start: Vec<P>,
        transition: Vec<P>,
        emission: Vec<P>,
    ) -> Result<Self, HmmError> {
        check_hmm_length("start", Some(states), start.len())?;
        check_hmm_length("transition", states.checked_mul(states), transition.len())?;
        check_hmm_length("emission", states.checked_mul(symbols), emission.len())?;
        Ok(Self {
            states,
            symbols,
            start,
            transition,
            emission,
        })
    }

    /// The count of the hidden states.
    pub fn states(&self) -> usize {
        self.states
    }

    /// The count of the observation symbols.
    pub fn symbols(&self) -> usize {
        self.symbols
    }

    /// The start vector: one entry for each state.
    pub fn start(&self) -> &[P] {
        &self.start
    }

    /// The transition in row-major order of (state, next state): entry `i * states + j` is the weight of `j` after `i`.
    pub fn transition(&self) -> &[P] {
        &self.transition
    }

    /// The emission in row-major order of (state, symbol): entry `i * symbols + o` is the weight of `o` at `i`.
    pub fn emission(&self) -> &[P] {
        &self.emission
    }
}

impl<P: Clone> HmmModel<P> {
    /// The factor graph of the model over the list `symbols`, where the symbol `y_t` at the position `t` is the observation of step `t`. The graph has one variable `x_t` of cardinality `states` for each position `t`, in the order of the positions, and the factors, in order: `[x_0]` with the start vector; for `t` from 1 to the last position, `[x_{t-1}, x_t]` with the transition; for `t` from 0 to the last position, `[x_t]` whose entry `i` is entry `i * symbols + y_t` of the emission. It returns `NoSymbols` for an empty list, and `Symbol` with the first symbol of the list that is not below the symbol count of the model, in that order. The belief of `x_t` from `run_normalized` of `tendrel-engine` on the graph is the smoothed belief of step `t`, given each symbol of the list. The filtered posterior of step `t` is the belief of the last variable from such a run of the graph over the symbols at the positions `0..=t`. The graph holds its own copy of each table, so one graph serves each later run.
    pub fn to_graph(&self, symbols: &[usize]) -> Result<FactorGraph<P>, HmmError> {
        if symbols.is_empty() {
            return Err(HmmError::NoSymbols);
        }
        if let Some((index, &symbol)) = symbols
            .iter()
            .enumerate()
            .find(|&(_, &symbol)| symbol >= self.symbols)
        {
            return Err(HmmError::Symbol {
                index,
                symbol,
                symbols: self.symbols,
            });
        }
        let mut factors = Vec::with_capacity(2 * symbols.len());
        factors.push((vec![0], self.start.clone()));
        for t in 1..symbols.len() {
            factors.push((vec![t - 1, t], self.transition.clone()));
        }
        for (t, &symbol) in symbols.iter().enumerate() {
            // In bounds: `i` is below `states`, `symbol` is below `self.symbols`, and `new` accepts an emission only with `states * symbols` entries.
            let column = (0..self.states)
                .map(|i| self.emission[i * self.symbols + symbol].clone())
                .collect();
            factors.push((vec![t], column));
        }
        Ok(FactorGraph::new(vec![self.states; symbols.len()], factors).expect(
            "invariant: `new` checked the length of each table, each scope names one variable or two distinct variables of the graph, and a column of the emission has one entry for each state",
        ))
    }
}

/// `TableLength` when `found` is not `expected`, and `TableSizeOverflow` when `expected` is `None`.
fn check_hmm_length(
    table: &'static str,
    expected: Option<usize>,
    found: usize,
) -> Result<(), HmmError> {
    let expected = expected.ok_or(HmmError::TableSizeOverflow { table })?;
    if found == expected {
        Ok(())
    } else {
        Err(HmmError::TableLength {
            table,
            expected,
            found,
        })
    }
}

/// The root of `node` in the union-find forest `parent`. Each node on the path from `node` gets a parent nearer to the root.
fn find_root(parent: &mut [usize], mut node: usize) -> usize {
    while parent[node] != node {
        parent[node] = parent[parent[node]];
        node = parent[node];
    }
    node
}

/// `Ok(())` when `reservation`, the result of a reservation of a list, is `Ok`, and else `Allocation` with `list`, `count` and the error of `reservation`.
fn reserved(
    list: &'static str,
    count: usize,
    reservation: Result<(), TryReserveError>,
) -> Result<(), GraphError> {
    reservation.map_err(|source| GraphError::Allocation {
        list,
        count,
        source,
    })
}

#[cfg(test)]
mod tests {
    //! The private `reserved` on the result of a reservation of `usize::MAX` entries of `usize`: the error value, with the error of the reservation as its source, and its text, under the list names `"schedule"` and `"index"` with the count `usize::MAX`, and under `"tree test"` with the count 7. Also `reserved` on the result of a reservation of 3 entries.

    use super::{GraphError, reserved};

    #[test]
    fn reserved_names_the_list_the_count_and_the_error() -> anyhow::Result<()> {
        let source = match Vec::<usize>::new().try_reserve_exact(usize::MAX) {
            Err(source) => source,
            Ok(()) => anyhow::bail!("the reservation of usize::MAX entries of usize succeeded"),
        };
        let rows = [
            (
                "schedule",
                usize::MAX,
                "no memory for the schedule list of 18446744073709551615 entries",
            ),
            (
                "index",
                usize::MAX,
                "no memory for the index list of 18446744073709551615 entries",
            ),
            (
                "tree test",
                7,
                "no memory for the tree test list of 7 entries",
            ),
        ];
        for (list, count, expected_text) in rows {
            let observed = reserved(
                list,
                count,
                Vec::<usize>::new().try_reserve_exact(usize::MAX),
            );
            let expected = Err(GraphError::Allocation {
                list,
                count,
                source: source.clone(),
            });
            anyhow::ensure!(
                observed == expected,
                "reserved for the list {list:?} with the count {count}: observed {observed:?}, expected {expected:?}"
            );
            let text = observed.map_err(|error| error.to_string());
            anyhow::ensure!(
                text == Err(expected_text.to_owned()),
                "text of reserved for the list {list:?} with the count {count}: observed {text:?}, expected Err({expected_text:?})"
            );
        }
        let observed = reserved("index", 3, Vec::<usize>::new().try_reserve_exact(3));
        anyhow::ensure!(
            observed == Ok(()),
            "reserved for the list \"index\" with a reservation of 3 entries: observed {observed:?}, expected Ok(())"
        );
        Ok(())
    }
}
