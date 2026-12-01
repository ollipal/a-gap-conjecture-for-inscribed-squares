//! Doorway yardsticks for inscribed squares.
//!
//! * [`exact`]: every inscribed square of a rational polygon, its doorways (splits), their
//!   area shares and its inradius, with every decision made in exact rational arithmetic.
//! * [`fp`]: the same square enumeration in floating point, used only by the search programs
//!   to propose polygons.  Nothing in the notes is claimed from floating point alone.
#![forbid(unsafe_code)]
pub mod exact;
pub mod fp;
pub mod selfcheck;
