//! Factor graphs: variables, factors, scopes and tables, with the tree test on the incidence graph.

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

/// The reason for which `FactorGraph::new` rejects its input.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum GraphError {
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

    /// Whether the incidence graph is a tree. The incidence graph has one node for each variable, one node for each factor, and one edge for each pair of a factor and a variable of its scope. The result is `true` exactly when the incidence graph has one or more nodes, is connected, and has an edge count of its node count minus 1.
    pub fn is_tree(&self) -> bool {
        let variable_count = self.cardinalities.len();
        let node_count = variable_count + self.scopes.len();
        let edge_count: usize = self.scopes.iter().map(Vec::len).sum();
        if edge_count + 1 != node_count {
            return false;
        }
        let mut parent: Vec<usize> = (0..node_count).collect();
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
        component_count == 1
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
