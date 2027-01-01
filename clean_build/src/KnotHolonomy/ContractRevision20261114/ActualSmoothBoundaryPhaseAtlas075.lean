import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryLocalPrimitive
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
An eta-free smooth phase patch for the SAME original boundary connection.
The original chart scalar primitive is pulled back through its actual chart;
the genuine inverse-chart derivative gives the original one-form readback.
No weak field, AE representative or C0 primitive field belongs to this atlas.
This is local data and its derivative-overlap edge, not yet a period hom or
an identification with the legacy zero-eta phase representation. UNBUILT.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261114.ActualSmoothBoundaryPhaseAtlas075
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryScalarConnection
open KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryLocalPrimitive

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

/-- No eta/potential fields: only a local phase of the actual smooth A. -/
structure SmoothScalarPhasePatch (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) where
  domain : Set (Complement (ASDGeometry.endKnot (K := K) side))
  domain_isOpen : IsOpen domain
  center_mem : p ∈ domain
  phase : Complement (ASDGeometry.endKnot (K := K) side) → ℝ
  phase_smooth : ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ phase domain
  phase_zero : phase p = 0
  phase_gradient : ∀ q ∈ domain, ∀ v : TangentSpace (𝓡 3) q,
    mfderiv (𝓡 3) 𝓘(ℝ,ℝ) phase q v =
      matrixDiagonalImag ((S.boundary side).val q v)

private theorem chartScalarPrimitive_pullback_gradient
    (side : Bool)
    (p q : Complement (ASDGeometry.endKnot (K := K) side))
    (psi : ComplementCoordinates → ℝ)
    (hq : q ∈ (extChartAt (𝓡 3) p).source)
    (hpd : HasFDerivAt psi
      (actualBoundaryChartScalarConnection S side p (extChartAt (𝓡 3) p q))
      (extChartAt (𝓡 3) p q)) (v : TangentSpace (𝓡 3) q) :
    mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (fun x => psi (extChartAt (𝓡 3) p x)) q v =
      matrixDiagonalImag ((S.boundary side).val q v) := by
  let e : PartialEquiv (Complement (ASDGeometry.endKnot (K := K) side))
      ComplementCoordinates := extChartAt (𝓡 3) p
  have hqd : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ComplementCoordinates) e q :=
    mdifferentiableAt_extChartAt (I := 𝓡 3) (x := p) (y := q) (by
      simpa only [extChartAt_source] using hq)
  have hcomp := mvfderiv_comp_apply q hpd.differentiableAt.mdifferentiableAt hqd v
  have hn : mvfderiv (𝓡 3) (fun x => psi (e x)) q v =
      actualBoundaryChartScalarConnection S side p (e q)
        ((NormedSpace.fromTangentSpace (e q))
          (mfderiv (𝓡 3) 𝓘(ℝ,ComplementCoordinates) e q v)) := by
    have hc : mvfderiv (𝓡 3) (fun x => psi (e x)) q v =
        actualBoundaryChartScalarConnection S side p (e q)
          ((NormedSpace.fromTangentSpace (e q)).toContinuousLinearMap
            (mfderiv (𝓡 3) 𝓘(ℝ,ComplementCoordinates) e q v)) := by
      simpa only [e,Function.comp_def,mvfderiv_eq_fderiv,hpd.fderiv,
        ContinuousLinearMap.comp_apply] using hcomp
    convert! hc using 1 <;> rfl
  have hinv : mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) e.symm (e q)
      (mfderiv (𝓡 3) 𝓘(ℝ,ComplementCoordinates) e q v) = v := by
    have hh := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := 𝓡 3) (x := p) (y := q) hq
    have hv := congrArg (fun L => L v) hh
    simp only [ModelWithCorners.range_eq_univ,mfderivWithin_univ,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hv
    convert! hv using 1 <;> rfl
  have hb : actualBoundaryChartScalarConnection S side p (e q)
      ((NormedSpace.fromTangentSpace (e q))
        (mfderiv (𝓡 3) 𝓘(ℝ,ComplementCoordinates) e q v)) =
      matrixDiagonalImag ((S.boundary side).val q v) := by
    change matrixDiagonalImag ((S.boundary side).val (e.symm (e q))
      (mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) e.symm (e q)
        ((NormedSpace.fromTangentSpace (e q)).symm
          ((NormedSpace.fromTangentSpace (e q))
            (mfderiv (𝓡 3) 𝓘(ℝ,ComplementCoordinates) e q v))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,hinv,e.left_inv hq]
  have hnormalized := hn.trans hb
  convert! hnormalized using 1 <;> rfl

private theorem chartScalarPrimitive_pullback_smooth
    (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (z0 : ComplementCoordinates) (R : ℝ) (psi : ComplementCoordinates → ℝ)
    (hpsi : ContDiffOn ℝ ∞ psi (Metric.ball z0 R)) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun q => psi (extChartAt (𝓡 3) p q))
      ((extChartAt (𝓡 3) p).source ∩ extChartAt (𝓡 3) p ⁻¹' Metric.ball z0 R) := by
  intro q hq
  have he : ContMDiffAt (𝓡 3) 𝓘(ℝ,ComplementCoordinates) ∞
      (extChartAt (𝓡 3) p) q :=
    contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) (x := p) (x' := q) (by
      simpa only [extChartAt_source] using hq.1)
  have hps : ContDiffAt ℝ ∞ psi (extChartAt (𝓡 3) p q) :=
    hpsi.contDiffAt (Metric.isOpen_ball.mem_nhds hq.2)
  exact (hps.contMDiffAt.comp q he).contMDiffWithinAt

/-- Proof-local constructor: only the already supplied chart primitive is
packaged here. Its concrete S-dependent record is elaborated separately
from selection of the original radial primitive witness. -/
private def chartScalarPrimitive_patch
    (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (R : ℝ) (hR : 0 < R) (psi : ComplementCoordinates → ℝ)
    (hzero : psi (extChartAt (𝓡 3) p p) = 0)
    (hsmooth : ContDiffOn ℝ ∞ psi (Metric.ball (extChartAt (𝓡 3) p p) R))
    (hgradient : ∀ z ∈ Metric.ball (extChartAt (𝓡 3) p p) R,
      HasFDerivAt psi (actualBoundaryChartScalarConnection S side p z) z) :
    SmoothScalarPhasePatch S side p := by
  have hcenter : p ∈ (extChartAt (𝓡 3) p).source ∩
      extChartAt (𝓡 3) p ⁻¹' Metric.ball (extChartAt (𝓡 3) p p) R := by
    refine And.intro (mem_extChartAt_source (I := 𝓡 3) p) ?_
    change dist (extChartAt (𝓡 3) p p) (extChartAt (𝓡 3) p p) < R
    simpa only [dist_self] using hR
  refine
    { domain := (extChartAt (𝓡 3) p).source ∩
        extChartAt (𝓡 3) p ⁻¹' Metric.ball (extChartAt (𝓡 3) p p) R
      domain_isOpen := isOpen_extChartAt_preimage' (I := 𝓡 3) p Metric.isOpen_ball
      center_mem := hcenter
      phase := fun q => psi (extChartAt (𝓡 3) p q)
      phase_smooth := chartScalarPrimitive_pullback_smooth side p
        (extChartAt (𝓡 3) p p) R psi hsmooth
      phase_zero := hzero
      phase_gradient := ?_ }
  intro q hq v
  exact chartScalarPrimitive_pullback_gradient S side p q psi hq.1
    (hgradient (extChartAt (𝓡 3) p q) hq.2) v

/-- The original S boundary smoothness and hAb closedness supply each
patch internally. No hS/late hR/weak-field assumption is added. -/
theorem smoothScalarPhasePatch_nonempty
    (hAb : AbelianBoundary S) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    Nonempty (SmoothScalarPhasePatch S side p) := by
  have hz0 : extChartAt (𝓡 3) p p ∈ (extChartAt (𝓡 3) p).target :=
    mem_extChartAt_target (I := 𝓡 3) p
  obtain ⟨R,hR,hRU,psi,hpsi0,hpsi,hd,hreconstruct⟩ :=
    exists_actualBoundaryChartScalarPrimitive (K := K) (disk := disk) (nu := nu)
      (omega := omega) S hAb side p (extChartAt (𝓡 3) p p) hz0
  exact Nonempty.intro (chartScalarPrimitive_patch S side p R hR psi hpsi0 hpsi hd)

/-- Actual patch differences have zero derivative on the full overlap.
The subsequent connected-overlap increment lemma must still be supplied
before gluing scalar endpoint transports or claiming a global period. -/
theorem smoothScalarPhasePatch_difference_mfderiv_zero
    (side : Bool)
    {a b : Complement (ASDGeometry.endKnot (K := K) side)}
    (A : SmoothScalarPhasePatch S side a) (B : SmoothScalarPhasePatch S side b)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (hq : q ∈ A.domain ∩ B.domain) :
    mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (fun x => A.phase x-B.phase x) q = 0 := by
  have hA : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) A.phase q :=
    (A.phase_smooth.contMDiffAt (A.domain_isOpen.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have hB : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) B.phase q :=
    (B.phase_smooth.contMDiffAt (B.domain_isOpen.mem_nhds hq.2)).mdifferentiableAt (by simp)
  have heq : mvfderiv (𝓡 3) A.phase q = mvfderiv (𝓡 3) B.phase q := by
    ext v
    have ha : mvfderiv (𝓡 3) A.phase q v =
        matrixDiagonalImag ((S.boundary side).val q v) := by
      convert! A.phase_gradient q hq.1 v using 1 <;> rfl
    have hb : mvfderiv (𝓡 3) B.phase q v =
        matrixDiagonalImag ((S.boundary side).val q v) := by
      convert! B.phase_gradient q hq.2 v using 1 <;> rfl
    exact ha.trans hb.symm
  have hz : mvfderiv (𝓡 3) (fun x => A.phase x-B.phase x) q = 0 := by
    change mvfderiv (𝓡 3) (A.phase-B.phase) q = 0
    rw [mvfderiv_sub hA hB,heq,sub_self]
  ext v
  have hv := congrArg (fun L => L v) hz
  convert! hv using 1 <;> rfl

end KnotHolonomy.ContractRevision20261114.ActualSmoothBoundaryPhaseAtlas075
end
