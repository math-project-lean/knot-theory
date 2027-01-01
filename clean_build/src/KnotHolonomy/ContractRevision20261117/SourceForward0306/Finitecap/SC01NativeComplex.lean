import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeDGlobal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
variable (I : ModelWithCorners ℝ E H)
variable [IsManifold I ∞ M]

private theorem nativeRawD_add (k : ℕ) (a b : NativeSmooth (M := M) I k) :
    nativeRawD I k (a.val+b.val) = nativeRawD I k a.val + nativeRawD I k b.val := by
  funext p
  let e := extChartAt I p
  have hz : e p ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hu : UniqueDiffWithinAt ℝ e.target (e p) := (uniqueDiffOn_extChartAt_target (I := I) p) (e p) hz
  have ha : DifferentiableWithinAt ℝ (nativeCoordinate I k a.val p) e.target (e p) :=
    (a.property p _ hz).differentiableWithinAt (by simp)
  have hb : DifferentiableWithinAt ℝ (nativeCoordinate I k b.val p) e.target (e p) :=
    (b.property p _ hz).differentiableWithinAt (by simp)
  change (localDAt I k (a.val+b.val) p p) =
    localDAt I k a.val p p + localDAt I k b.val p p
  unfold localDAt
  dsimp only
  rw [nativeCoordinate_add, extDerivWithin_add hu ha hb]
  rfl

private theorem nativeRawD_smul (k : ℕ) (c : ℂ) (a : NativeSmooth (M := M) I k) :
    nativeRawD I k (c • a.val) = c • nativeRawD I k a.val := by
  funext p
  let e := extChartAt I p
  have hz : e p ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hu : UniqueDiffWithinAt ℝ e.target (e p) := (uniqueDiffOn_extChartAt_target (I := I) p) (e p) hz
  have ha : DifferentiableWithinAt ℝ (nativeCoordinate I k a.val p) e.target (e p) :=
    (a.property p _ hz).differentiableWithinAt (by simp)
  change (localDAt I k (c • a.val) p p) = c • localDAt I k a.val p p
  unfold localDAt
  dsimp only
  rw [nativeCoordinate_smul, withinD_complexLinear hu ha c]
  rfl

def nativeD (k : ℕ) :
    NativeSmooth (M := M) I k →ₗ[ℂ] NativeSmooth (M := M) I (k+1) where
  toFun a := ⟨nativeRawD I k a.val, nativeRawD_smooth I k a⟩
  map_add' a b := Subtype.ext (nativeRawD_add I k a b)
  map_smul' c a := Subtype.ext (nativeRawD_smul I k c a)

theorem nativeD_sq (k : ℕ) :
    (nativeD (M := M) I (k+1)).comp (nativeD (M := M) I k) = 0 := by
  ext a : 1
  apply Subtype.ext
  funext p
  apply nativeCoordinate_center_injective I _ p
  let e := extChartAt I p
  have hz : e p ∈ e.target := e.map_source (mem_extChartAt_source p)
  change nativeCoordinate I (k+2) (nativeRawD I (k+1) (nativeD I k a).val) p (e p) =
    nativeCoordinate I (k+2) 0 p (e p)
  rw [nativeCoordinate_nativeRawD I (k+1) (nativeD I k a) p (e p) hz, nativeCoordinate_zero, Pi.zero_apply]
  have hE : EqOn (nativeCoordinate I (k+1) (nativeD I k a).val p)
      (extDerivWithin (nativeCoordinate I k a.val p) e.target) e.target :=
    fun z hz => nativeCoordinate_nativeRawD I k a p z hz
  rw [extDerivWithin_congr' hE hz]
  exact extDerivWithin_extDerivWithin_apply (a.property p _ hz) (by simp)
    (uniqueDiffOn_extChartAt_target p) (extChartAt_target_subset_closure_interior hz) hz

#print axioms nativeD
#print axioms nativeD_sq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
