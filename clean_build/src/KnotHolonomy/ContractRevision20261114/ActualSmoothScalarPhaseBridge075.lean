import KnotHolonomy.ContractRevision20261114.ActualSmoothBoundaryPhaseAtlas075
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.PathConnected

/-!
The actual smooth S boundary patches have compatible endpoint increments
along any genuine continuous shared edge. Their whole intersection need
not be connected or convex. Zero differential is pulled back to each
actual chart; the stock MeanValue open-fiber theorem supplies local
constancy using small convex balls internally. A continuous edge then
has locally constant phase difference on its connected parameter interval.
No derivative of the edge, weak eta, legacy representation or SOURCE
connected-overlap/cell hypothesis is used. SOURCE_ONLY/UNBUILT.
-/
/-!
NEWOWN source-only bridge, in a NEW namespace. It does not import or adopt
ActualSmoothScalarPhaseIncrement075. The original cb1ed20f source and its
historical failure metadata remain unchanged; lost87461 compiler raw is
not reconstructed and no diagnosis of that failure is inferred here.
The same actual atlas supplies all patches. The linear zero-derivative
cut is now a fully typed generic surjective-precomposition argument.
Actual parent elaboration/axiom checks are still required.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPhaseBridge075
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualSmoothBoundaryPhaseAtlas075

/-- Pure linear algebra cut: evaluation on a surjective input map suffices.
The tangent-space canonical equivalence is supplied only at the later call. -/
private theorem clm_eq_zero_of_surjective_precomp
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (B : G →L[ℝ] E)
    (hB : Function.Surjective B) (hzero : L.comp B = 0) : L = 0 := by
  ext w
  obtain ⟨v,hv⟩ := hB w
  have hz := congrArg (fun T : G →L[ℝ] F => T v) hzero
  change L (B v) = 0 at hz
  rw [hv] at hz
  exact hz

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

private theorem scalar_restriction_locallyConstant
    (side : Bool) (U : Set (Complement (ASDGeometry.endKnot (K := K) side)))
    (hU : IsOpen U) (f : Complement (ASDGeometry.endKnot (K := K) side) → ℝ)
    (hf : ∀ q ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) f q)
    (hzero : ∀ q ∈ U, mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q = 0) :
    IsLocallyConstant (fun q : U => f q) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro p
  let e : PartialEquiv (Complement (ASDGeometry.endKnot (K := K) side))
      ComplementCoordinates := extChartAt (𝓡 3) (p : Complement (ASDGeometry.endKnot (K := K) side))
  let V : Set ComplementCoordinates := e.target ∩ e.symm ⁻¹' U
  let g : ComplementCoordinates → ℝ := f ∘ e.symm
  have hV : IsOpen V :=
    (continuousOn_extChartAt_symm (I := 𝓡 3) (p : Complement (ASDGeometry.endKnot (K := K) side))).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 3) _) hU
  have hInv (z : ComplementCoordinates) (hz : z ∈ V) :
      MDifferentiableAt 𝓘(ℝ,ComplementCoordinates) (𝓡 3) e.symm z := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3)
      (x := (p : Complement (ASDGeometry.endKnot (K := K) side))) hz.1
    simpa only [ModelWithCorners.range_eq_univ,mdifferentiableWithinAt_univ] using h
  have hg : DifferentiableOn ℝ g V := by
    intro z hz
    exact ((hf (e.symm z) hz.2).comp z (hInv z hz)).differentiableAt.differentiableWithinAt
  have hgzero : V.EqOn (fderiv ℝ g) 0 := by
    intro z hz
    have hz' : mvfderiv (𝓡 3) f (e.symm z) = 0 := by
      simp only [mvfderiv,hzero (e.symm z) hz.2,ContinuousLinearMap.comp_zero]
    have hc := mvfderiv_comp z (hf (e.symm z) hz.2) (hInv z hz)
    rw [hz',ContinuousLinearMap.zero_comp] at hc
    have hc' : (fderiv ℝ g z).comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap = 0 := by
      simpa only [g,mvfderiv_eq_fderiv] using hc
    apply ContinuousLinearMap.ext
    intro v
    change (fderiv ℝ g z) v = 0
    have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace z).symm v)) hc'
    change (fderiv ℝ g z)
      ((NormedSpace.fromTangentSpace z) ((NormedSpace.fromTangentSpace z).symm v)) = 0 at hv
    rw [ContinuousLinearEquiv.apply_symm_apply] at hv
    exact hv
  have hFiber : IsOpen (V ∩ g ⁻¹' {f p}) :=
    hV.isOpen_inter_preimage_of_fderiv_eq_zero hg hgzero {f p}
  let W : Set (Complement (ASDGeometry.endKnot (K := K) side)) :=
    e.source ∩ e ⁻¹' (V ∩ g ⁻¹' {f p})
  have hW : IsOpen W := isOpen_extChartAt_preimage' (I := 𝓡 3) _ hFiber
  have hp : (p : Complement (ASDGeometry.endKnot (K := K) side)) ∈ e.source :=
    mem_extChartAt_source (I := 𝓡 3) _
  have hp' : e.symm (e p) = p := e.left_inv hp
  refine ⟨Subtype.val ⁻¹' W,hW.preimage continuous_subtype_val,?_,?_⟩
  · change (p : Complement (ASDGeometry.endKnot (K := K) side)) ∈ e.source ∧
      e p ∈ V ∩ g ⁻¹' {f p}
    refine ⟨hp,⟨⟨e.map_source hp,?_⟩,?_⟩⟩
    · change e.symm (e p) ∈ U
      rw [hp']
      exact p.property
    · change f (e.symm (e p)) = f p
      rw [hp']
  · intro q hq
    have hq' : f (e.symm (e q)) = f p := hq.2.2
    change f (q : Complement (ASDGeometry.endKnot (K := K) side)) = f p
    rwa [e.left_inv hq.1] at hq'

/-- The phase difference is locally constant on the actual open overlap,
not necessarily constant on all of that overlap. -/
theorem smoothScalarPhasePatch_difference_locallyConstant
    (side : Bool)
    {a b : Complement (ASDGeometry.endKnot (K := K) side)}
    (A : SmoothScalarPhasePatch S side a) (B : SmoothScalarPhasePatch S side b) :
    IsLocallyConstant (fun q : ↥(A.domain ∩ B.domain) => A.phase q-B.phase q) := by
  apply scalar_restriction_locallyConstant side (A.domain ∩ B.domain)
    (A.domain_isOpen.inter B.domain_isOpen) (fun q => A.phase q-B.phase q)
  · intro q hq
    have hA := A.phase_smooth.contMDiffAt (A.domain_isOpen.mem_nhds hq.1)
    have hB := B.phase_smooth.contMDiffAt (B.domain_isOpen.mem_nhds hq.2)
    exact (hA.sub hB).mdifferentiableAt (by simp)
  · intro q hq
    exact smoothScalarPhasePatch_difference_mfderiv_zero S side A B q hq

/-- Only a continuous shared edge in the intersection is required.
Neither edge differentiability nor a connected-overlap premise is used. -/
theorem smoothScalarPhasePatch_increment_eq_of_joinedIn
    (side : Bool)
    {a b x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (A : SmoothScalarPhasePatch S side a) (B : SmoothScalarPhasePatch S side b)
    (hxy : JoinedIn (A.domain ∩ B.domain) x y) :
    A.phase y-A.phase x = B.phase y-B.phase x := by
  rcases hxy with ⟨edge,hedge⟩
  let edgeIn : unitInterval → ↥(A.domain ∩ B.domain) := fun t => ⟨edge t,hedge t⟩
  have he : Continuous edgeIn := edge.continuous.subtype_mk hedge
  have hlc := (smoothScalarPhasePatch_difference_locallyConstant S side A B).comp_continuous he
  have hd := hlc.apply_eq_of_preconnectedSpace (0 : unitInterval) 1
  have hdiff : A.phase x-B.phase x = A.phase y-B.phase y := by
    simpa only [Function.comp_def,edgeIn,Path.source,Path.target] using hd
  linarith

end KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPhaseBridge075
end
