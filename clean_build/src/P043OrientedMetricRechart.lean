import P043PartialMetricRechart
import P037OrientedGeometry

/-! Sign refinement retains the identical intrinsic tangent metric. This
is only the original fixed linear recoordinatization, in both slots. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrientedMetricRechart
open P037NativeAtlas P037MetricGluing P037GlobalMetric P037OrientedCharts
universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} [NeZero m] {ι : Type u}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (A : P037OrientedGeometry.CalibrationData I C)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
local notation "D" => P037OrientedGeometry.charts I C A
local notation "Dcov" => P037OrientedGeometry.charts_cover I C A covers
local notation "gD" => P037OrientedGeometry.metric I C A covers g

theorem tangent_read (p : M) (v w : E) :
    tangentTensor I D Dcov gD p v w=tangentTensor I C covers g p v w := by
  obtain ⟨a,ha⟩ := Dcov p
  have hp : p∈(C a.1).source := by
    apply signSource_subset I C A.sign a.1 a.2
    change p∈(refinedChart I C A.sign A.locally_constant a).source at ha
    rwa [refinedChart_source] at ha
  rw [tangentTensor_at_chart I D Dcov gD a p ha,
    tangentTensor_at_chart I C covers g a.1 p hp]
  let R := signEquiv (m:=m) a.2
  have hd : mfderiv I 𝓘(ℝ,NativeE m) (D a) p=
      R.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ,NativeE m) (C a.1) p) := by
    have hh := mfderiv_comp p
      (R.toDiffeomorph.contMDiff.mdifferentiable (by simp) (C a.1 p))
      ((C a.1).mdifferentiableAt (by simp) hp)
    have hR : mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) R.toDiffeomorph (C a.1 p)=
        R.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      ext v
      change fderiv ℝ R (C a.1 p) v=R v
      rw [R.hasFDerivAt.fderiv]
      rfl
    rw [hR] at hh
    exact hh
  change g.tensor a.1 (R.symm (R (C a.1 p)))
    (R.symm (mfderiv I 𝓘(ℝ,NativeE m) (D a) p v))
    (R.symm (mfderiv I 𝓘(ℝ,NativeE m) (D a) p w))=_
  rw [hd,ContinuousLinearEquiv.symm_apply_apply]
  change g.tensor a.1 (C a.1 p)
    (R.symm (R (mfderiv I 𝓘(ℝ,NativeE m) (C a.1) p v)))
    (R.symm (R (mfderiv I 𝓘(ℝ,NativeE m) (C a.1) p w)))=_
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem chartTensor_read
    (L : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
    (z v w : NativeE m) :
    P043PartialMetricRechart.tensor I D Dcov gD L z v w=
      P043PartialMetricRechart.tensor I C covers g L z v w :=
  tangent_read I C A covers g (L.symm z)
    (mfderiv 𝓘(ℝ,NativeE m) I L.symm z v)
    (mfderiv 𝓘(ℝ,NativeE m) I L.symm z w)

#print axioms tangent_read
#print axioms chartTensor_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OrientedMetricRechart
end
