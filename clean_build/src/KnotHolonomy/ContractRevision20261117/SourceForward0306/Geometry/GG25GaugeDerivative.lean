import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualSignedGaugeConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
theorem movingGauge_derivative {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : H → E ≃ₗᵢ[ℝ] E) (A : H→E) (t w : H)
    (cJ : DifferentiableAt ℝ (fun q : H×E=>J q.1 q.2) (t,A t))
    (cA : DifferentiableAt ℝ A t) :
    fderiv ℝ (fun y=>J y (A y)) t w =
      fderiv ℝ (fun y=>J y (A t)) t w + J t (fderiv ℝ A t w) := by
  let G (q : H×E) := J q.1 q.2
  let L := fderiv ℝ G (t,A t)
  have h (v : H→E) (e : v t=A t) (c : DifferentiableAt ℝ v t) :
      fderiv ℝ (fun y=>J y (v y)) t w = L (w,fderiv ℝ v t w) := by
    have hh : DifferentiableAt ℝ G (t,v t) := by rw [e]; exact cJ
    have cc := (hh.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk c.hasFDerivAt)).fderiv
    have z := DFunLike.congr_fun cc w
    change _ = fderiv ℝ G (t,v t) (w,fderiv ℝ v t w) at z
    rw [e] at z; exact z
  rw [h A rfl cA,h (fun _=>A t) rfl (differentiableAt_const _)]
  have hz : fderiv ℝ (fun _ : H => A t) t = 0 := (hasFDerivAt_const (A t) t).fderiv
  rw [hz]
  have vert (v : E) : L (0,v)=J t v := by
    have hh := (cJ.hasFDerivAt.comp (A t) ((hasFDerivAt_const t (A t)).prodMk (hasFDerivAt_id (A t)))).fderiv
    have ev := DFunLike.congr_fun hh v
    change fderiv ℝ (J t) (A t) v = L (0,v) at ev
    exact ev.symm.trans (DFunLike.congr_fun (J t).toContinuousLinearEquiv.hasFDerivAt.fderiv v)
  rw [←vert]
  simpa using (L.map_add (w,0) (0,fderiv ℝ A t w))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.movingGauge_derivative
