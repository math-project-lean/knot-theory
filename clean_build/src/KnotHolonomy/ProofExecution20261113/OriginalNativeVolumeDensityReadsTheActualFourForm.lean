import GeometryPhysicalMeasure
import NativeSites036
import ActualJacobian
import TwistedMatrix
import SaturatedSets
import K036RetainedPhysical
import P043SourceIncomingCanonicalReadPrefix
import P043GlobalOriginalCylinderOutgoingCoreReadback
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential


open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeVolumeDensityReadsTheActualFourForm

universe u

set_option quotPrecheck false
local notation "bb" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
private def frameVector (R : Plane ≃L[ℝ] Plane) (k : Fin 4) := R (Knot036.Chart.unit k)
private theorem density4_pull (L : Plane →L[ℝ] Plane) (G H : (Plane →L[ℝ] Plane →L[ℝ] ℝ))
    (h : ∀ v w, H (L v) (L w) = G v w) :
    metricDensity bb G = |L.det| * metricDensity bb H := by
  have he : G = metricLinearPullback L H := by
    ext v w
    exact (h v w).symm
  rw [he,metricDensity_linearPullback]
  have he' : (metricBasisMatrix bb L).det = L.det := by
    have hM : metricBasisMatrix bb L = LinearMap.toMatrix bb bb L.toLinearMap := by
      ext i j
      rw [LinearMap.toMatrix_apply]; rfl
    rw [hM,LinearMap.det_toMatrix]
  rw [he']

private theorem frame_volume (G : (Plane →L[ℝ] Plane →L[ℝ] ℝ)) (R : Plane ≃L[ℝ] Plane)
    (hd : 0 < ((bb).toMatrix (frameVector R)).det)
    (hg : ∀ i j, G (frameVector R i) (frameVector R j) = if i = j then 1 else 0) :
    0 < R.toContinuousLinearMap.det ∧ metricDensity bb G * R.toContinuousLinearMap.det = 1 := by
  let L : Plane →L[ℝ] Plane := R.toContinuousLinearMap
  have he : LinearMap.toMatrix bb bb L.toLinearMap = (bb).toMatrix (frameVector R) := by
    ext i j
    simp only [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply,frameVector,unit,
      OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]; rfl
  have hp : 0 < L.det := by
    rw [← he,LinearMap.det_toMatrix] at hd
    exact hd
  refine ⟨hp,?_⟩
  have h : SourcePositiveMetricGram.metricGram bb (metricLinearPullback L G) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change G (R (bb i)) (R (bb j)) = _
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    exact hg i j
  have hh : metricDensity bb (metricLinearPullback L G) = 1 := by
    unfold metricDensity
    rw [h,Matrix.det_one,Real.sqrt_one]
  rw [density4_pull L _ G (fun _ _ => rfl),abs_of_pos hp,mul_comm] at hh
  exact hh

private theorem top_transform (B : Plane [⋀^Fin 4]→L[ℝ] ℂ) (T : Plane →L[ℝ] Plane) :
    (B (T ∘ Knot036.Chart.unit)).re = T.det * (B Knot036.Chart.unit).re := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let f := (Complex.reCLM.compContinuousAlternatingMap B).toAlternatingMap
  have he : ⇑e = Knot036.Chart.unit := by
    funext i
    simp only [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [← he]
  change f (T.toLinearMap ∘ e) = T.toLinearMap.det * f e
  have h := congrArg (fun a : Plane [⋀^Fin 4]→ₗ[ℝ] ℝ => a (T.toLinearMap ∘ e))
    (f.eq_smul_basis_det e)
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_comp,
    Module.Basis.det_self, mul_one] at h
  exact h.trans (mul_comm _ _)

private theorem eq_frame (R : Plane ≃L[ℝ] Plane) (e : Fin 4 → Plane)
    (he : ∀ j, R (bb j) = e j) : frameVector R = e := by
  funext i
  simpa only [frameVector, Knot036.Chart.unit, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply] using he i

theorem native_volume_density_reads_the_actual_four_form :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
        (Fin.cast CC.dimension_four.symm a)
      let ρ := metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor i z)
      0 < ρ ∧ ∀ B : Knot036.Chart.Plane [⋀^Fin 4]→L[ℝ] ℂ,
        ρ * (B F).re = (B Knot036.Chart.unit).re := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC i z hz F ρ
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let A := w.Q.D7.native
  let g := w.Q.D8.metric
  let R := Geometry.GG37.nativeMetricFrameCLE A g i z hz
  have he : frameVector R = F := eq_frame R F
    (Geometry.GG37.nativeMetricFrameCLE_apply_basis A g i z hz)
  have hvol := frame_volume (g.tensor i z) R
    (by rw [he]; exact (Geometry.GG37.nativeMetricFrame_positive_Gram A g i z hz).1)
    (by rw [he]; exact Geometry.GG37.nativeMetricFrame_orthonormal A g i z hz)
  have h : ρ * R.toContinuousLinearMap.det = 1 := hvol.2
  constructor
  · exact pos_of_mul_pos_left (show 0 < ρ * R.toContinuousLinearMap.det by rw [h]; exact zero_lt_one) hvol.1.le
  intro B
  rw [← he]
  change ρ * (B (R.toContinuousLinearMap ∘ Knot036.Chart.unit)).re = _
  exact (congrArg (ρ * ·) (top_transform B R.toContinuousLinearMap)).trans
    ((mul_assoc ρ R.toContinuousLinearMap.det (B Knot036.Chart.unit).re).symm.trans
      ((congrArg (· * (B Knot036.Chart.unit).re) h).trans (one_mul _)))

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
      let F := fun a : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric i z
        (Fin.cast CC.dimension_four.symm a)
      let ρ := metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (CC.metric.tensor i z)
      0 < ρ ∧ ∀ B : Knot036.Chart.Plane [⋀^Fin 4]→L[ℝ] ℂ,
        ρ * (B F).re = (B Knot036.Chart.unit).re := native_volume_density_reads_the_actual_four_form.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeVolumeDensityReadsTheActualFourForm
