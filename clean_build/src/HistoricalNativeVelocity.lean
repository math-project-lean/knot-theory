import HistoricalOpenIntervalC1
open Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
theorem native739_velocity_identity (y : ℝ → Model 4) (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) y t 1 = deriv y t := by
  rw [mfderiv_eq_fderiv]
  rfl
#print axioms native739_velocity_identity
