import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeFilledWedge
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open SC01 SC03 SC06 ContinuousAlternatingMap
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  [IsManifold I ∞ M] [IsManifold J ∞ N]
variable {f : N → M} (hf : ContMDiff J I ∞ f)
local notation "NForm" => (NativeSmooth (M:=M) I)
local notation "PB" => nativeSmoothPullback I J hf

theorem nativePullback_filledWedgeThree (i : Fin 4) (a : NForm i.val) (b : NForm (3-i.val)) :
    PB 3 (filledWedgeThree I i a b) =
      filledWedgeThree J i (PB i.val a) (PB (3-i.val) b) := by
  apply Subtype.ext
  funext p
  let L : E' →L[ℝ] E := mfderiv J I f p
  fin_cases i
  · exact complexWedge₀_comp (E := E) (F := E') 3 (a.val (f p)) (b.val (f p)) L
  · exact complexWedge₁_comp (E := E) (F := E') 2 (a.val (f p)) (b.val (f p)) L
  · exact complexWedge₁_comp (E := E) (F := E') 2 (b.val (f p)) (a.val (f p)) L
  · exact complexWedge₀_comp (E := E) (F := E') 3 (b.val (f p)) (a.val (f p)) L

theorem nativePullback_filledWedgeFour (i : Fin 5) (a : NForm i.val) (b : NForm (4-i.val)) :
    PB 4 (filledWedgeFour I i a b) =
      filledWedgeFour J i (PB i.val a) (PB (4-i.val) b) := by
  apply Subtype.ext
  funext p
  let L : E' →L[ℝ] E := mfderiv J I f p
  fin_cases i
  · exact complexWedge₀_comp (E := E) (F := E') 4 (a.val (f p)) (b.val (f p)) L
  · exact complexWedge₁_comp (E := E) (F := E') 3 (a.val (f p)) (b.val (f p)) L
  · exact complexWedge₂₂_comp (E := E) (E' := E') (a.val (f p)) (b.val (f p)) L
  · exact congrArg Neg.neg (complexWedge₁_comp (E := E) (F := E') 3 (b.val (f p)) (a.val (f p)) L)
  · exact complexWedge₀_comp (E := E) (F := E') 4 (b.val (f p)) (a.val (f p)) L

theorem nativePullback_smoothFirstConj (k : ℕ) (a : NForm k) :
    PB k (smoothFirstConj I k a) = smoothFirstConj J k (PB k a) := by
  apply Subtype.ext
  funext p
  ext v
  rfl

#print axioms nativePullback_filledWedgeThree
#print axioms nativePullback_filledWedgeFour
#print axioms nativePullback_smoothFirstConj
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
