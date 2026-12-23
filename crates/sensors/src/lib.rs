//! An experiment on the choice of the next sensor to read, over the temperatures of the Intel Berkeley Research Lab data (<http://db.csail.mit.edu/labdata/labdata.html>). The data give three parts of consecutive days: the fit part, the adequacy part and the decision part. Six Gaussian models are fitted on the fit part, one for each length of a covariance that falls with the distance between two sensors. In each bin of 10 minutes where each kept sensor has a value, a rule names 5 readable sensors one after the other and gets their values, and the mixture of the models then predicts the target sensors. Each conditional mean and variance is computed on exact rationals by `read` or `variance_after` of `tendrel_gaussian::Gaussian`. The stages are `folds`, `export` and `run`.

mod bound;
mod data;
mod ensemble;
mod error;
mod fit;
mod number;
mod parallel;
mod pins;
mod score;
mod stages;

pub use bound::greatest_mixture_variance;
pub use data::{
    DAYS, FileSource, Layout, LineCounts, Part, Row, Source, positions, presence, values,
};
pub use ensemble::{Belief, Ensemble, Prediction, READS, Request};
pub use error::SensorsError;
pub use fit::{DistanceModel, HourMeans, LENGTHS, distance_models, pooled_covariance};
pub use pins::{Controls, Counts, Design, check_reference, check_same_set, controls};
pub use score::{Accuracy, Verdict, accuracy, day_errors, passed_days, verdict};
pub use stages::{export, folds, run};
