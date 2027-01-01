import KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarPeriod
import KnotHolonomy.ContractRevision20261031.ActualBoundaryPhaseNativeTransport
import TauCeti.AlgebraicTopology.UniversalCover.Action
import Mathlib.Analysis.Convex.Contractible

/-!
The literal original scalar path integral on the ACTUAL boundary universal
cover gives a full SU(2) gauge. Its local representatives use the original
native scalar phase, are smooth, and solve the original parallel equation.
The inverse-prepending convention of the existing universal-cover action
is exposed in the exact real and full-SU(2) deck formulae.
No quotient descent, actual cap identification, or axis extension is inferred
from this module alone. In particular no punctured gauge is declared smooth
at the axis merely from integrality.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold unitInterval Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapUniversalGauge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry ManifoldConnections FlatCorrespondence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261031
open NativeLocalConeCoordinateReadout ActualBoundaryEndpointHomotopyGrid
open ActualBoundaryPhaseNativeTransport
open SourceActualBoundaryScalarEndpoint SourceActualBoundaryScalarPeriod
open TauCeti

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Local topology of the retained actual knot complement follows from
its existing open coordinate embedding. No topology premise is added. -/
theorem actualBoundary_stronglyLocallyContractible (K : Representative) (anchor : Circle) :
    StronglyLocallyContractibleSpace (Complement K) := by
  letI : StronglyLocallyContractibleSpace (Model 3) := by
    constructor
    intro q
    rw [Filter.hasBasis_self]
    intro U hU
    obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨Metric.ball q r,Metric.ball_mem_nhds q hr,
      (convex_ball q r).contractibleSpace ⟨q,Metric.mem_ball_self hr⟩,hrU⟩
  exact (nativeConeModelCoordinates_isOpenEmbedding K anchor).stronglyLocallyContractibleSpace

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (anchor : Circle) (side : Bool)

/-- Literal endpoint/path-class evaluation on the existing universal cover. -/
def actualBoundaryUniversalPrimitive (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side))
    (e : UniversalCover b) : ℝ :=
  actualBoundaryScalarPathClassIntegral S hS anchor side hAb b e.proj e.path

@[simp] theorem actualBoundaryUniversalPrimitive_basepoint (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryUniversalPrimitive S hS anchor side hAb b
      (UniversalCover.basepointLift b : UniversalCover b) = 0 := by
  rw [UniversalCover.basepointLift_coe]
  exact actualBoundaryScalarPathClassIntegral_refl S hS anchor side hAb b

/-- A path in the actual universal cover supplies its exact original
scalar increment; this is derived from unique path lifting. -/
theorem actualBoundaryUniversalPrimitive_increment (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side))
    {e f : UniversalCover b} (p : Path e f) :
    actualBoundaryUniversalPrimitive S hS anchor side hAb b f =
      actualBoundaryUniversalPrimitive S hS anchor side hAb b e +
        actualBoundaryScalarPathIntegral S hS anchor side hAb
          (p.map (UniversalCover.continuous_proj b)) := by
  letI := actualBoundary_stronglyLocallyContractible
    (ASDGeometry.endKnot (K := K) side) anchor
  obtain ⟨a,rfl⟩ := UniversalCover.surjective_ofBasedPath b e
  let gamma := p.map (UniversalCover.continuous_proj b)
  let hp := UniversalCover.isCoveringMap b
  have hlift : p.toContinuousMap =
      hp.liftPath gamma (UniversalCover.ofBasedPath b a) gamma.source := by
    apply (hp.eq_liftPath_iff' (γ_0 := gamma.source) (Γ := p.toContinuousMap)).2
    exact ⟨rfl,p.source⟩
  have hend : f = UniversalCover.ofBasedPath b (BasedPath.append a gamma) := by
    calc
      f = p 1 := p.target.symm
      _ = hp.liftPath gamma (UniversalCover.ofBasedPath b a) gamma.source 1 :=
        congrArg (fun q : C(I,UniversalCover b) => q 1) hlift
      _ = UniversalCover.ofBasedPath b (BasedPath.append a gamma) :=
        UniversalCover.liftPath_apply_one_eq_ofBasedPath_append gamma
  calc
    _ = actualBoundaryUniversalPrimitive S hS anchor side hAb b
        (UniversalCover.ofBasedPath b (BasedPath.append a gamma)) := congrArg _ hend
    _ = actualBoundaryUniversalPrimitive S hS anchor side hAb b
        (UniversalCover.ofBasedPath b a) +
        actualBoundaryScalarPathIntegral S hS anchor side hAb gamma := by
      change actualBoundaryUniversalPrimitive S hS anchor side hAb b
        (UniversalCover.ofBasedPath b (BasedPath.ofPath (a.toPath.trans gamma))) = _
      rw [UniversalCover.ofBasedPath_ofPath]
      exact actualBoundaryScalarPathIntegral_trans S hS anchor side hAb a.toPath gamma

/-- Inverse prepending subtracts the actual real period. -/
theorem actualBoundaryUniversalPrimitive_smul (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side))
    (g : FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) b)
    (e : UniversalCover b) :
    actualBoundaryUniversalPrimitive S hS anchor side hAb b (g • e) =
      actualBoundaryUniversalPrimitive S hS anchor side hAb b e -
        Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor side hAb b g) := by
  rcases e with ⟨p,q⟩
  change actualBoundaryScalarPathClassIntegral S hS anchor side hAb b p
      (g⁻¹.toPath.trans q) = _
  rw [actualBoundaryScalarPathClassIntegral_trans]
  change Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor side hAb b g⁻¹) +
      actualBoundaryScalarPathClassIntegral S hS anchor side hAb b p q = _
  rw [map_inv]
  change -Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor side hAb b g) +
      actualBoundaryScalarPathClassIntegral S hS anchor side hAb b p q =
    actualBoundaryScalarPathClassIntegral S hS anchor side hAb b p q -
      Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor side hAb b g)
  ring

/-- Exact local readback of the actual universal-cover primitive. -/
theorem exists_actualBoundaryUniversalPrimitive_local (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side)) (e : UniversalCover b) :
    ∃ W : Set (UniversalCover b), IsOpen W ∧ e ∈ W ∧
      ∀ f ∈ W,
        actualBoundaryUniversalPrimitive S hS anchor side hAb b f =
          actualBoundaryUniversalPrimitive S hS anchor side hAb b e +
            (actualBoundaryLocalPhaseData S hS anchor side hAb e.proj).phase
              (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor f.proj) -
            (actualBoundaryLocalPhaseData S hS anchor side hAb e.proj).phase
              (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor e.proj) := by
  letI := actualBoundary_stronglyLocallyContractible
    (ASDGeometry.endKnot (K := K) side) anchor
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb e.proj
  let V : Set (UniversalCover b) := (C ∘ UniversalCover.proj) ⁻¹' A.domain
  have hC : Continuous C := (nativeConeModelCoordinates_isOpenEmbedding _ anchor).continuous
  have hV : IsOpen V := A.domain_isOpen.preimage
    (hC.comp (UniversalCover.continuous_proj b))
  have he : e ∈ V := A.center_mem
  refine ⟨pathComponentIn V e,hV.pathComponentIn e,mem_pathComponentIn_self he,?_⟩
  intro f hf
  let p := hf.somePath
  have hi := actualBoundaryUniversalPrimitive_increment S hS anchor side hAb b p
  have hl := actualBoundaryScalarPathIntegral_local S hS anchor side hAb
    (p.map (UniversalCover.continuous_proj b)) e.proj (fun t => hf.somePath_mem t)
  rw [hl] at hi
  exact (by simpa only [add_sub_assoc] using hi)

theorem actualBoundaryUniversalPrimitive_continuous (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side)) :
    Continuous (actualBoundaryUniversalPrimitive S hS anchor side hAb b) := by
  rw [continuous_iff_continuousAt]
  intro e
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb e.proj
  let P := actualBoundaryUniversalPrimitive S hS anchor side hAb b
  have hC : Continuous C := (nativeConeModelCoordinates_isOpenEmbedding _ anchor).continuous
  have hpsi : ContinuousAt A.phase (C e.proj) :=
    (A.phase_smooth.contDiffAt (A.domain_isOpen.mem_nhds A.center_mem)).continuousAt
  have hphase : ContinuousAt (fun f : UniversalCover b => A.phase (C f.proj)) e :=
    Filter.Tendsto.comp hpsi ((hC.comp (UniversalCover.continuous_proj b)).tendsto e)
  have hmodel : ContinuousAt (fun f : UniversalCover b => P e + A.phase (C f.proj) -
      A.phase (C e.proj)) e := (continuousAt_const.add hphase).sub continuousAt_const
  obtain ⟨W,hW,he,hlocal⟩ := exists_actualBoundaryUniversalPrimitive_local
    S hS anchor side hAb b e
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds he] with f hf
  exact hlocal f hf

def actualBoundaryUniversalGauge (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side)) (e : UniversalCover b) : SU2 :=
  SU2Characters.meridian (-actualBoundaryUniversalPrimitive S hS anchor side hAb b e)

theorem actualBoundaryUniversalGauge_continuous (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side)) :
    Continuous (actualBoundaryUniversalGauge S hS anchor side hAb b) := by
  have hc : Continuous (fun e => (actualBoundaryUniversalGauge S hS anchor side hAb b e : Matrix2)) :=
    meridianMatrix_contDiff.continuous.comp
      (actualBoundaryUniversalPrimitive_continuous S hS anchor side hAb b).neg
  exact hc.subtype_mk _

@[simp] theorem actualBoundaryUniversalGauge_basepoint (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryUniversalGauge S hS anchor side hAb b
      (UniversalCover.basepointLift b : UniversalCover b) = 1 := by
  simp only [actualBoundaryUniversalGauge,actualBoundaryUniversalPrimitive_basepoint,
    neg_zero,meridian_zero]

theorem actualBoundaryUniversalGauge_smul (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side))
    (g : FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) b)
    (e : UniversalCover b) :
    actualBoundaryUniversalGauge S hS anchor side hAb b (g • e) =
      SU2Characters.meridian
        (Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor side hAb b g)) *
      actualBoundaryUniversalGauge S hS anchor side hAb b e := by
  unfold actualBoundaryUniversalGauge
  rw [actualBoundaryUniversalPrimitive_smul,←meridian_add]
  congr 1
  ring

/-- A local physical gauge on the ORIGINAL boundary, with an arbitrary
constant fixed by the value in the actual universal cover. -/
def actualBoundaryLocalParallelGauge (hAb : AbelianBoundary S)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) (c : ℝ)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) : SU2 :=
  SU2Characters.meridian
    (c - (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase
      (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor p))

theorem actualBoundaryLocalParallelGauge_smooth (hAb : AbelianBoundary S)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) (c : ℝ)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (hp : nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor p ∈
      (actualBoundaryLocalPhaseData S hS anchor side hAb a).domain) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,Matrix2) ∞
      (fun q => (actualBoundaryLocalParallelGauge S hS anchor side hAb a c q : Matrix2)) p := by
  have hf := actualBoundaryPhase_native_smooth S hS anchor side hAb a p hp
  exact meridianMatrix_contDiff.contDiffAt.comp_contMDiffAt (contMDiffAt_const.sub hf)

theorem actualBoundaryLocalParallelGauge_parallel (hAb : AbelianBoundary S)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) (c : ℝ)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (hp : nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor p ∈
      (actualBoundaryLocalPhaseData S hS anchor side hAb a).domain)
    (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3)
        (fun q => (actualBoundaryLocalParallelGauge S hS anchor side hAb a c q : Matrix2)) p v +
      (S.boundary side).val p v *
        (actualBoundaryLocalParallelGauge S hS anchor side hAb a c p : Matrix2) = 0 := by
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb a
  let f := fun q => A.phase
    (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor q)
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) f p :=
    (actualBoundaryPhase_native_smooth S hS anchor side hAb a p hp).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ)
      (fun _ : Complement (ASDGeometry.endKnot (K := K) side) => c) p := mdifferentiableAt_const
  have harg := hc.sub hf
  have hargD : mvfderiv (𝓡 3) (fun q => c - f q) p v = -mvfderiv (𝓡 3) f p v := by
    have he := congrArg (fun D => D v) (mvfderiv_fun_sub hc hf)
    simpa only [mvfderiv_const,ContinuousLinearMap.sub_apply,zero_apply,zero_sub,
      ContinuousLinearMap.neg_apply] using he
  have hd := meridianMatrix_mvfderiv (𝓡 3) harg v
  change mvfderiv (𝓡 3) (fun q => (SU2Characters.meridian (c - f q) : Matrix2)) p v =
    mvfderiv (𝓡 3) (fun q => c - f q) p v •
      (H * (SU2Characters.meridian (c - f p) : Matrix2)) at hd
  rw [hargD] at hd
  have ha : (S.boundary side).val p v = mvfderiv (𝓡 3) f p v • H :=
    actualBoundaryPhase_native_gradient S hS anchor side hAb a p hp v
  change mvfderiv (𝓡 3) (fun q => (SU2Characters.meridian (c - f q) : Matrix2)) p v +
    (S.boundary side).val p v * (SU2Characters.meridian (c - f p) : Matrix2) = 0
  rw [hd,ha]
  simp only [neg_smul,smul_mul_assoc,neg_add_cancel]

theorem exists_actualBoundaryUniversalGauge_local_readback (hAb : AbelianBoundary S)
    (b : Complement (ASDGeometry.endKnot (K := K) side)) (e : UniversalCover b) :
    ∃ W : Set (UniversalCover b), IsOpen W ∧ e ∈ W ∧
      ∀ f ∈ W,
        actualBoundaryUniversalGauge S hS anchor side hAb b f =
          actualBoundaryLocalParallelGauge S hS anchor side hAb e.proj
            ((actualBoundaryLocalPhaseData S hS anchor side hAb e.proj).phase
              (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor e.proj) -
              actualBoundaryUniversalPrimitive S hS anchor side hAb b e) f.proj := by
  obtain ⟨W,hW,he,hlocal⟩ := exists_actualBoundaryUniversalPrimitive_local
    S hS anchor side hAb b e
  refine ⟨W,hW,he,?_⟩
  intro f hf
  unfold actualBoundaryUniversalGauge actualBoundaryLocalParallelGauge
  rw [hlocal f hf]
  congr 1
  ring

#print axioms actualBoundaryUniversalPrimitive_increment
#print axioms actualBoundaryUniversalPrimitive_smul
#print axioms actualBoundaryUniversalGauge_continuous
#print axioms actualBoundaryUniversalGauge_smul
#print axioms actualBoundaryLocalParallelGauge_parallel
#print axioms exists_actualBoundaryUniversalGauge_local_readback
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapUniversalGauge
