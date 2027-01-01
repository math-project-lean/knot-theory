import ScalarDescent036

noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open Knot036.Chart
open Knot036.Trivial
open GG29Construction

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (R0 : NativeOrderedTensorData A V (neutral B) 0)

local notation "C" => Geometry.GG37.nativeColour A V B

private def scalarAt (i : A.Chart) : RGB ≃ₗᵢ[ℝ] NativeOrdered A.dimension 0 (V i) :=
  (C i).symm.trans (continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm

private theorem scalarAt_eval (i : A.Chart) (c : RGB) (q : Fin 0 → A.Model) :
    scalarAt B i c q = (C i).symm c := by
  let e := continuousMultilinearCurryFin0 ℝ A.Model (V i)
  change (e.symm ((C i).symm c)) q = (C i).symm c
  calc
    _ = (e.symm ((C i).symm c)) 0 :=
      congrArg (fun w : Fin 0 → A.Model => (e.symm ((C i).symm c)) w) (Subsingleton.elim _ _)
    _ = _ := e.apply_symm_apply _

private def scalarFamily (φ : M → RGB) (i : A.Chart) (z : A.Model) :
    NativeOrdered A.dimension 0 (V i) :=
  (A.domain i).indicator (fun y => scalarAt B i (φ (A.projection i y))) z

private theorem scalarFamily_read (φ : M → RGB) (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    scalarFamily B φ i z = scalarAt B i (φ (A.projection i z)) :=
  Set.indicator_of_mem hz _

def makeScalar (L : NativeAtlasLaws A) (φ : M → RGB)
    (h : ∀ i, ContDiffOn ℝ ∞ (φ ∘ A.projection i) (A.domain i)) :
    ActualNativeCores.Scalar A V (neutral B) R0 := by
  refine NativeCompactCore.ofFamily (R := R0.toNativeLinearTransport) (scalarFamily B φ)
    ?_ ?_ univ isCompact_univ ?_ ?_
  · intro i
    exact ((scalarAt B i).contDiff.comp_contDiffOn (h i)).congr
      (fun z hz => scalarFamily_read B φ i z hz)
  · constructor
    · intro i g z hz
      change scalarFamily B φ i (A.deck i g z) = R0.deck i g z (scalarFamily B φ i z)
      have ha : z ∈ A.arrowDomain (L.deckArrow i g) := by
        rwa [L.deckArrow_domain]
      have hp : A.projection i (A.deck i g z) = A.projection i z := by
        simpa only [L.deckArrow_source, L.deckArrow_target, L.deckArrow_apply i g z hz] using
          A.arrow_projection (L.deckArrow i g) z ha
      rw [scalarFamily_read B φ i _ (A.deck_mem i g z hz), scalarFamily_read B φ i z hz]
      apply ContinuousMultilinearMap.ext
      intro q
      rw [R0.deck_apply i g z hz]
      simp only [scalarAt_eval, hp, neutral, ContinuousLinearEquiv.refl_apply]
    · intro a z hz
      change scalarFamily B φ (A.targetChart a) (A.arrow a z) =
        R0.overlap a z (scalarFamily B φ (A.sourceChart a) z)
      rw [scalarFamily_read B φ _ _ (A.arrow_mem a z hz),
        scalarFamily_read B φ _ _ (A.arrowDomain_subset a hz)]
      apply ContinuousMultilinearMap.ext
      intro q
      rw [R0.overlap_apply a z hz]
      simp only [scalarAt_eval]
      apply (C (A.targetChart a)).injective
      simp only [neutral, colour_read, LinearIsometryEquiv.apply_symm_apply,
        A.arrow_projection a z hz]
  · intro i z _ hz
    exact (hz (Set.mem_univ (A.projection i z))).elim
  · intro i z hz
    exact Set.indicator_of_notMem hz _

private theorem makeScalar_val (L : NativeAtlasLaws A) (φ : M → RGB)
    (h : ∀ i, ContDiffOn ℝ ∞ (φ ∘ A.projection i) (A.domain i)) (i : A.Chart) (z : A.Model) :
    (makeScalar B R0 L φ h).val i z = scalarFamily B φ i z := rfl

theorem nativeValue_make (L : NativeAtlasLaws A) (φ : M → RGB)
    (h : ∀ i, ContDiffOn ℝ ∞ (φ ∘ A.projection i) (A.domain i))
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    nativeValue B R0 (makeScalar B R0 L φ h) i z = φ (A.projection i z) := by
  rw [nativeValue, makeScalar_val, scalarFamily_read B φ i z hz, scalarAt_eval,
    LinearIsometryEquiv.apply_symm_apply]

def fixedScalar (L : NativeAtlasLaws A) : RGB →ₗ[ℝ] ActualNativeCores.Scalar A V (neutral B) R0 where
  toFun c := makeScalar B R0 L (fun _ => c) (fun _ => contDiffOn_const)
  map_add' c d := by
    apply NativeCompactCore.ext_on
    intro i z hz
    change (makeScalar B R0 L (fun _ => c + d) _).val i z =
      (makeScalar B R0 L (fun _ => c) _).val i z + (makeScalar B R0 L (fun _ => d) _).val i z
    simp only [makeScalar_val, scalarFamily_read B _ i z hz, map_add]
  map_smul' t c := by
    apply NativeCompactCore.ext_on
    intro i z hz
    change (makeScalar B R0 L (fun _ => t • c) _).val i z =
      t • (makeScalar B R0 L (fun _ => c) _).val i z
    simp only [makeScalar_val, scalarFamily_read B _ i z hz, map_smul]

theorem nativeValue_fixed (L : NativeAtlasLaws A) (c : RGB)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    nativeValue B R0 (fixedScalar B R0 L c) i z = c :=
  nativeValue_make B R0 L (fun _ => c) (fun _ => contDiffOn_const) i z hz

#print axioms makeScalar
#print axioms nativeValue_make
#print axioms fixedScalar
#print axioms nativeValue_fixed
end Knot036.Coh
end
