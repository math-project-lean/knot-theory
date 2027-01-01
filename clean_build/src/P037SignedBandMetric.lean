import P037ProductBandMaps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMaps
open P037OpenPartial P037BandPoints P037MetricGluing
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary

variable {Y E H : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H Y] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y]
local notation "J" => I.prod 𝓘(ℝ,ℝ)
variable (γ : ℝ) (hγ : 0 < γ)

def signedBandToCylinder : PartialDiffeomorph J J (Y × gg40SignedTailTime γ) (Y × ℝ) ∞ :=
  (bandToSigned I γ hγ).symm.trans (bandToCylinder I γ hγ)

theorem signedBandToCylinder_value (q : Y × gg40SignedTailTime γ)
    (hq : q ∈ (signedBandToCylinder I γ hγ).source) :
    signedBandToCylinder I γ hγ q = (q.1,2-q.2.val) := by
  let b := bandToSigned (Y := Y) I γ hγ
  let p := b.symm q
  have hb : q ∈ b.target := hq.1
  have he : b p = q := b.right_inv hb
  change bandToCylinder I γ hγ p = _
  rw [bandToCylinder_value,←he,bandToSigned_value]
  apply Prod.ext
  · rfl
  · change 2+p.2.val=2-(-p.2.val)
    ring

def signedToCylinderExtension : PartialDiffeomorph J J (Y × gg40SignedTailTime γ) (Y × ℝ) ∞ :=
  (productOpenInclusion I (gg40SignedTailTime γ) (signedNonempty γ hγ)).trans (productReflection I 2)

theorem signedToCylinderExtension_source :
    (signedToCylinderExtension (Y := Y) I γ hγ).source = univ := by
  ext p
  change (p ∈ (productOpenInclusion I (gg40SignedTailTime γ) _).source ∧ _ ∈ univ) ↔ p ∈ univ
  rw [productOpenInclusion_source]
  simp

theorem signedToCylinderExtension_derivative (q : Y × gg40SignedTailTime γ) (v : E × ℝ) :
    mfderiv J J (signedToCylinderExtension I γ hγ) q v = (v.1,-v.2) := by
  let P := productOpenInclusion (M := Y) I (gg40SignedTailTime γ) (signedNonempty γ hγ)
  let R := productReflection (Y := Y) I 2
  have hp : q ∈ P.source := by rw [productOpenInclusion_source];trivial
  have hr : P q ∈ R.source := mem_univ _
  have hc := mfderiv_comp q (R.mdifferentiableAt (by simp) hr) (P.mdifferentiableAt (by simp) hp)
  change (mfderiv J J (signedToCylinderExtension I γ hγ) q : E × ℝ →L[ℝ] E × ℝ) =
    (mfderiv J J R (P q)).comp (mfderiv J J P q) at hc
  rw [productOpenInclusion_derivative I] at hc
  have hv := congrArg (fun D : E × ℝ →L[ℝ] E × ℝ => D v) hc
  exact hv.trans (productReflection_derivative I 2 (P q) v)

theorem signedBandToCylinder_derivative (q : Y × gg40SignedTailTime γ)
    (hq : q ∈ (signedBandToCylinder I γ hγ).source) (v : E × ℝ) :
    mfderiv J J (signedBandToCylinder I γ hγ) q v = (v.1,-v.2) := by
  have he : (signedBandToCylinder I γ hγ : Y × gg40SignedTailTime γ → Y × ℝ) =ᶠ[𝓝 q]
      signedToCylinderExtension I γ hγ := by
    filter_upwards [(signedBandToCylinder I γ hγ).open_source.mem_nhds hq] with p hp
    exact signedBandToCylinder_value I γ hγ p hp
  have hd := he.mfderiv_eq (I := J) (I' := J)
  exact (congrArg (fun D : E × ℝ →L[ℝ] E × ℝ => D v) hd).trans
    (signedToCylinderExtension_derivative I γ hγ q v)

theorem signedBandToCylinder_metric
    (g : Y → E →L[ℝ] E →L[ℝ] ℝ)
    (q : Y × gg40SignedTailTime γ) (hq : q ∈ (signedBandToCylinder I γ hγ).source)
    (v w : E × ℝ) :
    realProductForm (g (signedBandToCylinder I γ hγ q).1)
      (mfderiv J J (signedBandToCylinder I γ hγ) q v)
      (mfderiv J J (signedBandToCylinder I γ hγ) q w) =
      realProductForm (g q.1) v w := by
  rw [signedBandToCylinder_derivative I γ hγ q hq v,
    signedBandToCylinder_derivative I γ hγ q hq w,signedBandToCylinder_value I γ hγ q hq]
  change g q.1 v.1 w.1 + (-v.2)*(-w.2) = g q.1 v.1 w.1 + v.2*w.2
  ring

theorem signedBand_chart_metric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Y → E →L[ℝ] E →L[ℝ] ℝ)
    (f : PartialDiffeomorph J 𝓘(ℝ,F) (Y × gg40SignedTailTime γ) F ∞)
    (c : PartialDiffeomorph J 𝓘(ℝ,F) (Y × ℝ) F ∞)
    (z : F) (hz : z ∈ ((f.symm.trans (signedBandToCylinder I γ hγ)).trans c).source)
    (v w : F) :
    let T := (f.symm.trans (signedBandToCylinder I γ hγ)).trans c
    chartTensor J (fun p : Y × ℝ => realProductForm (g p.1)) c (T z)
      (fderiv ℝ T z v) (fderiv ℝ T z w) =
      chartTensor J (fun p : Y × gg40SignedTailTime γ => realProductForm (g p.1)) f z v w := by
  exact chartTensor_cross J J (signedBandToCylinder I γ hγ) f c
    (fun p : Y × gg40SignedTailTime γ => realProductForm (g p.1))
    (fun p : Y × ℝ => realProductForm (g p.1))
    (fun p hp u v => signedBandToCylinder_metric I γ hγ g p hp u v) z hz v w

#print axioms signedBandToCylinder_derivative
#print axioms signedBandToCylinder_metric
#print axioms signedBand_chart_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMaps
