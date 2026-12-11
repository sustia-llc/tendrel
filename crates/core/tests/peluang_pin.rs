//! The pin of peluang in two files of the repo root, which is two folders above the manifest folder of this package: the `rev` of the package `Peluang` in `lean/lake-manifest.json` against the commit after `#` in the `source` line of the block of `peluang` in `Cargo.lock`. Each file is read as text. An object of the manifest is the text from a `{` to the next `}`, and a block of the lock is the text from a line `[[package]]` to the next one.

use std::error::Error;
use std::path::Path;

/// The text of the file `relative` under the repo root, or `Err` with the path and the error of the read.
fn read(relative: &str) -> Result<String, Box<dyn Error>> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(relative);
    std::fs::read_to_string(&path).map_err(|error| format!("{}: {error}", path.display()).into())
}

/// The string value of the first key `key` in `object`: the text between two `"` after `"key"`, a `:` and white space. It is `None` when `object` has no such key, and when the value does not start with `"` or has no closing `"`.
fn string_value<'a>(object: &'a str, key: &str) -> Option<&'a str> {
    let (_, after_key) = object.split_once(&format!("\"{key}\""))?;
    let value = after_key.trim_start().strip_prefix(':')?.trim_start();
    let (value, _) = value.strip_prefix('"')?.split_once('"')?;
    Some(value)
}

/// The `rev` of the one object of `manifest` whose `name` is `Peluang`. It is `Err` when the count of such objects is not 1, and when that object has no string `rev`.
fn manifest_rev(manifest: &str) -> Result<&str, Box<dyn Error>> {
    let packages: Vec<&str> = manifest
        .split('{')
        .map(|chunk| chunk.split_once('}').map_or(chunk, |(object, _)| object))
        .filter(|object| string_value(object, "name") == Some("Peluang"))
        .collect();
    let [package] = *packages.as_slice() else {
        return Err(format!(
            "lean/lake-manifest.json: observed {} object(s) with the name Peluang, expected 1",
            packages.len()
        )
        .into());
    };
    string_value(package, "rev")
        .ok_or_else(|| "lean/lake-manifest.json: the object of Peluang has no string `rev`".into())
}

/// The commit of the one block of `lock` whose name is `peluang`: the text after the last `#` of its `source` line, before the closing `"`. It is `Err` when the count of such blocks is not 1, and when that block has no `source` line with a `#`.
fn lock_commit(lock: &str) -> Result<&str, Box<dyn Error>> {
    let blocks: Vec<&str> = lock
        .split("[[package]]")
        .filter(|block| block.lines().any(|line| line == "name = \"peluang\""))
        .collect();
    let [block] = *blocks.as_slice() else {
        return Err(format!(
            "Cargo.lock: observed {} block(s) with the name peluang, expected 1",
            blocks.len()
        )
        .into());
    };
    block
        .lines()
        .find_map(|line| line.strip_prefix("source = \"")?.strip_suffix('"'))
        .and_then(|source| source.rsplit_once('#'))
        .map(|(_, commit)| commit)
        .ok_or_else(|| "Cargo.lock: the block of peluang has no `source` line with a `#`".into())
}

/// Whether `text` is 40 characters, each one a digit or a letter from `a` to `f`.
fn is_commit(text: &str) -> bool {
    text.len() == 40
        && text
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

#[test]
fn manifest_rev_is_the_lock_commit() -> Result<(), Box<dyn Error>> {
    let manifest = read("lean/lake-manifest.json")?;
    let lock = read("Cargo.lock")?;
    let rev = manifest_rev(&manifest)?;
    let commit = lock_commit(&lock)?;
    assert!(
        is_commit(rev),
        "the rev of Peluang in lean/lake-manifest.json: observed {rev:?}, expected 40 hex digits"
    );
    assert!(
        is_commit(commit),
        "the commit of peluang in Cargo.lock: observed {commit:?}, expected 40 hex digits"
    );
    assert!(
        rev == commit,
        "the rev of Peluang in lean/lake-manifest.json: observed {rev}, expected the commit of peluang in Cargo.lock, {commit}"
    );
    Ok(())
}
