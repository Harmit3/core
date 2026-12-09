import Lake
open Lake DSL

package «wots-chain»

@[default_target]
lean_lib WotsChain

@[default_target]
lean_exe axioms where
  root := `Axioms
