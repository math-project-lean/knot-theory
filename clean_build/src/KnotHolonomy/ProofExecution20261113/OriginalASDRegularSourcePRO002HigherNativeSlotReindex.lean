import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeRows
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeSlotReindex

open OriginalASDRegularSourcePRO002HigherHodgeRows
open OriginalASDRegularSourcePRO002HigherHodgeAlgebra

theorem same_native_tensor_rank (p j : ℕ) : CovariantSobolev.tensorRank p j = j + p := by
  induction j with
  | zero => simp only [CovariantSobolev.tensorRank, Nat.zero_add]
  | succ j ih => simp only [CovariantSobolev.tensorRank, ih] <;> omega

abbrev NativeTwoJet (j : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 j

abbrev Prefix (j : ℕ) := (Fin j → Fin 4) × Fin ASDDomains.coefficientDimension

def sameNativeTwoIndexEquiv (j : ℕ) :
    CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 2 j ≃
      Prefix j × Fin 4 × Fin 4 := by
  let slots : (Fin (CovariantSobolev.tensorRank 2 j) → Fin 4) ≃
      (Fin j → Fin 4) × (Fin 2 → Fin 4) :=
    (Equiv.arrowCongr (finCongr (same_native_tensor_rank 2 j)) (Equiv.refl (Fin 4))).trans
      (Fin.appendEquiv j 2).symm
  let shuffle : ((Fin j → Fin 4) × (Fin 2 → Fin 4)) ×
      Fin ASDDomains.coefficientDimension ≃
      Prefix j × (Fin 2 → Fin 4) :=
    { toFun := fun x => ((x.1.1,x.2),x.1.2)
      invFun := fun x => ((x.1.1,x.2),x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((Equiv.prodCongr slots (Equiv.refl (Fin ASDDomains.coefficientDimension))).trans
    shuffle).trans (Equiv.prodCongr (Equiv.refl (Prefix j)) (finTwoArrowEquiv (Fin 4)))

/-- This is exactly the same Euclidean native tuple, with its derivative
prefix and coefficient slot separated from its last two tensor slots. -/
def sameNativeTwoJetReindex (j : ℕ) : NativeTwoJet j ≃ₗᵢ[ℝ] Rows (Prefix j) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (sameNativeTwoIndexEquiv j)

theorem sameNativeTwoJetReindex_value (j : ℕ) (u : NativeTwoJet j)
    (d : Fin j → Fin 4) (c : Fin ASDDomains.coefficientDimension) (i k : Fin 4) :
    sameNativeTwoJetReindex j u ((d,c),i,k) =
      u (fun t => Fin.append d ![i,k] (Fin.cast (same_native_tensor_rank 2 j) t),c) := by
  rfl

/-- The original signed finite Hodge row operator on the unchanged native
jet space, using an isometric index rearrangement only. -/
def sameNativeSelfdualAlternatingRows (j : ℕ) (s : ℝ) :
    NativeTwoJet j →L[ℝ] NativeTwoJet j :=
  (sameNativeTwoJetReindex j).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((selfdualAlternatingRows (Prefix j) s).comp
      (sameNativeTwoJetReindex j).toContinuousLinearEquiv.toContinuousLinearMap)

theorem sameNativeSelfdualAlternatingRows_value (j : ℕ) (s : ℝ) (u : NativeTwoJet j)
    (d : Fin j → Fin 4) (c : Fin ASDDomains.coefficientDimension) (i k : Fin 4) :
    sameNativeSelfdualAlternatingRows j s u
      (fun t => Fin.append d ![i,k] (Fin.cast (same_native_tensor_rank 2 j) t),c) =
      (1 / 2 : ℝ) *
        (antisymmetricRow (fun a b => u
          (fun t => Fin.append d ![a,b] (Fin.cast (same_native_tensor_rank 2 j) t),c)) i k +
        s * hodgeRow (antisymmetricRow (fun a b => u
          (fun t => Fin.append d ![a,b] (Fin.cast (same_native_tensor_rank 2 j) t),c))) i k) := by
  rw [← sameNativeTwoJetReindex_value j (sameNativeSelfdualAlternatingRows j s u) d c i k]
  change sameNativeTwoJetReindex j
    ((sameNativeTwoJetReindex j).symm
      (selfdualAlternatingRows (Prefix j) s (sameNativeTwoJetReindex j u))) ((d,c),i,k) = _
  rw [(sameNativeTwoJetReindex j).apply_symm_apply]
  exact selfdualAlternatingRows_value (Prefix j) s (sameNativeTwoJetReindex j u) ((d,c),i,k)

theorem same_native_signed_hodge_rows_have_a_uniform_norm_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ u : NativeTwoJet j, ‖sameNativeSelfdualAlternatingRows j s u‖ ≤ C * ‖u‖ := by
  obtain ⟨C,hC,hBound⟩ := same_signed_rows_have_a_uniform_norm_bound (Prefix j)
  refine ⟨C,hC,?_⟩
  intro s hs u
  change ‖(sameNativeTwoJetReindex j).symm
    (selfdualAlternatingRows (Prefix j) s (sameNativeTwoJetReindex j u))‖ ≤ C * ‖u‖
  rw [(sameNativeTwoJetReindex j).symm.norm_map]
  simpa only [(sameNativeTwoJetReindex j).norm_map] using
    hBound s hs (sameNativeTwoJetReindex j u)

theorem same_native_signed_hodge_rows_preserve_MemLp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0∞) (j : ℕ)
    (s : Ω → ℝ) (u : Ω → NativeTwoJet j)
    (hs : AEStronglyMeasurable s μ) (hSign : ∀ᵐ q ∂μ, s q = 1 ∨ s q = -1)
    (hu : MemLp u p μ) :
    MemLp (fun q => sameNativeSelfdualAlternatingRows j (s q) (u q)) p μ := by
  have hReindex := hu.continuousLinearMap_comp (sameNativeTwoJetReindex j).toContinuousLinearEquiv.toContinuousLinearMap
  have hRows := same_signed_rows_preserve_MemLp (Prefix j) μ p s
    (fun q => sameNativeTwoJetReindex j (u q)) hs hSign hReindex
  exact hRows.continuousLinearMap_comp (sameNativeTwoJetReindex j).symm.toContinuousLinearEquiv.toContinuousLinearMap

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeSlotReindex
