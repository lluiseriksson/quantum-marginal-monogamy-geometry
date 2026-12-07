import Lake
open Lake DSL

package «quantum-marginal-monogamy-geometry» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib QuantumMarginalMonogamy where
  roots := #[`QuantumMarginalMonogamy]
