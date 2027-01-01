import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCore
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPrimitiveReadback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter Function Manifold
open scoped Topology Manifold ContDiff BigOperators
open KnotHolonomy.Geometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace KnotHolonomy.ContractRevision20261125.P003.P038BoundaryCompactPacket
universe u

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open CompatibleCover BoundaryI01Atlas BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryActualAtlas BoundaryActualFullOverlap BoundaryActualColourTransition
open BoundaryActualMixedColour BoundaryActualTransport BoundaryEndColour
open BoundaryPhysicalTangentInverse BoundaryActualPrimitiveReadback BoundaryActualCoreMatching
open BoundaryFullLiftOverlap BoundaryFixedTimeDiffeomorph
set_option maxRecDepth 1024
set_option profiler false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Bundle BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotTubeMap
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "𝒜ₚ" => (BoundaryActualAtlas.atlas S hS side)
local notation "T₀" => (BoundaryActualTransport.transport S hS side)
local notation "Y" => (ASDGeometry.endKnot (K := K) side)
local notation "E" => BoundaryI01Atlas.E3
local notation "V" => BoundaryActualTransport.Fiber
local notation "H" => HilbertSU2
local notation "J" => (𝓘(ℝ,E))
local notation "C₃" => (𝓡 3)

/-! Four elementary overlap facts recovered from the exact read-only P033 source. -/
theorem fullArrow_normal_norm (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    {x : E} (hx : x ∈ (fullArrow S hS side c c' F).domain) :
    ‖(splitModel ((fullArrow S hS side c c' F).toFun x)).2‖ = ‖(splitModel x).2‖ := by
  have h := fullOverlap_cover (fullLift S hS side c) (fullLift S hS side c') F
    ((coordinateOverlap_source S hS side c c' F x).1 hx.1.1).2.1
  rw [← coordinateOverlap_fullPoint S hS side c c' F hx.1.1] at h
  have he := congrArg (fun p => ‖p.1.2‖) h
  change ‖NormalCone.coverMap n (splitModel ((fullArrow S hS side c c' F).toFun x)).2‖ =
    ‖NormalCone.coverMap n (splitModel x).2‖ at he
  simpa only [NormalCone.coverMap_norm] using he

theorem fullArrow_regular (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    {x : E} (hx : x ∈ (fullArrow S hS side c c' F).domain) (hz : (splitModel x).2 ≠ 0) :
    (fullArrow S hS side c c' F).toFun x ∈ regularDomain S hS side c' := by
  refine ⟨hx.2,?_⟩
  intro he
  have h := fullArrow_normal_norm S hS side c c' F hx
  rw [he,norm_zero] at h
  exact hz (norm_eq_zero.mp h.symm)

theorem fullArrow_physical (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c c' : Circle)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    {x : E} (hx : x ∈ (fullArrow S hS side c c' F).domain) (hz : (splitModel x).2 ≠ 0) :
    physicalPoint S side c' ((fullArrow S hS side c c' F).toFun x) = physicalPoint S side c x := by
  apply Subtype.ext
  rw [physicalPoint_coe S hS side c' (fullArrow_regular S hS side c c' F hx hz),
    physicalPoint_coe S hS side c ⟨hx.1.2,hz⟩]
  exact (fullArrow S hS side c c' F).projection x hx

theorem continuous_eq_of_offAxis {U : Set E} (hU : IsOpen U)
    {f g : E → HilbertSU2} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ x ∈ U, (splitModel x).2 ≠ 0 → f x = g x) {x : E} (hx : x ∈ U) : f x = g x := by
  by_cases hz : (splitModel x).2 = 0
  · let ξ : E2 → E := fun z => splitModel.symm ((splitModel x).1,z)
    have hξ : Continuous ξ := splitModel.symm.continuous.comp
      (continuous_const.prodMk continuous_id)
    have hξ0 : ξ 0 = x := by
      apply splitModel.injective
      change splitModel (splitModel.symm ((splitModel x).1,0)) = splitModel x
      rw [splitModel.apply_symm_apply]
      exact Prod.ext rfl hz.symm
    have hf' : ContinuousAt (f ∘ ξ) 0 := by
      have hc : ContinuousAt f (ξ 0) := by rw [hξ0]; exact hf.continuousAt (hU.mem_nhds hx)
      exact hc.comp hξ.continuousAt
    have hg' : ContinuousAt (g ∘ ξ) 0 := by
      have hc : ContinuousAt g (ξ 0) := by rw [hξ0]; exact hg.continuousAt (hU.mem_nhds hx)
      exact hc.comp hξ.continuousAt
    have hlim : f (ξ 0) = g (ξ 0) := by
      apply tendsto_nhds_unique_of_eventuallyEq
        (hf'.mono_left (show 𝓝[≠] (0 : E2) ≤ 𝓝 (0 : E2) from nhdsWithin_le_nhds))
        (hg'.mono_left (show 𝓝[≠] (0 : E2) ≤ 𝓝 (0 : E2) from nhdsWithin_le_nhds))
      have hD : ∀ᶠ z : E2 in 𝓝[≠] (0 : E2), ξ z ∈ U := by
        apply nhdsWithin_le_nhds
        apply hξ.continuousAt
        rw [hξ0]
        exact hU.mem_nhds hx
      have hn : ∀ᶠ z : E2 in 𝓝[≠] (0 : E2), z ≠ 0 := self_mem_nhdsWithin
      filter_upwards [hD,hn] with z hzD hzne
      apply he (ξ z) hzD
      change (splitModel (ξ z)).2 ≠ 0
      simpa only [ξ,splitModel.apply_symm_apply] using hzne
    simpa only [hξ0] using hlim
  · exact he x hx hz



private def bodyPoint : (𝒜ₚ).Chart → E → Complement Y
  | .inl c => physicalPoint S side c
  | .inr p => (regularChart Y p).symm

private def bodyColor : (𝒜ₚ).Chart → E → H ≃ₗᵢ[ℝ] H
  | .inl c => colour S hS side c
  | .inr _ => fun _ => LinearIsometryEquiv.refl ℝ H

private theorem axisCase (c : Circle) {x : E} (h : (splitModel x).2 = 0) :
    fullProjection Y n c x ∈ Set.range Y := by
  use ((fullChart c).symm x).1
  simp only [fullProjection, fullChart_symm_apply, tubeSourceCover, h, normalCover_zero,
    tubeMap_zero]

private def punctured (i : (𝒜ₚ).Chart) : Set E :=
  (𝒜ₚ).domain i ∩ (𝒜ₚ).projection i ⁻¹' (Set.range Y)ᶜ

private theorem punctured_full (c : Circle) {x : E} :
    x ∈ punctured S hS side (.inl c) ↔ x ∈ regularDomain S hS side c := by
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro hz
    exact hx.2 (axisCase (K := K) (n := n) side c hz)
  · intro hx
    refine ⟨hx.1, ?_⟩
    change fullProjection Y n c x ∉ Set.range Y
    rw [← physicalPoint_coe S hS side c hx]
    exact (physicalPoint S side c x).property

private theorem punctured_reg (p : Complement Y) {x : E} :
    x ∈ punctured S hS side (.inr p) ↔ x ∈ (regularChart Y p).target := by
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx, ((regularChart Y p).symm x).property⟩

private theorem punctured_open (i : (𝒜ₚ).Chart) : IsOpen (punctured S hS side i) := by
  cases i with
  | inl c =>
    convert regularDomain_open S hS side c using 1
    exact Set.ext (fun _ => punctured_full S hS side c)
  | inr p =>
    convert (regularChart Y p).open_target using 1
    exact Set.ext (fun _ => punctured_reg S hS side p)

private theorem bodyPoint_proj (i : (𝒜ₚ).Chart) {x : E} (hx : x ∈ punctured S hS side i) :
    (bodyPoint S hS side i x).val = (𝒜ₚ).projection i x := by
  cases i with
  | inl c => exact physicalPoint_coe S hS side c ((punctured_full S hS side c).mp hx)
  | inr p => rfl

private theorem bodyPoint_smooth (i : (𝒜ₚ).Chart) :
    ContMDiffOn J C₃ ∞ (bodyPoint S hS side i) (punctured S hS side i) := by
  cases i with
  | inl c =>
    exact (physicalPoint_smooth S hS side c).mono (fun _ hx => (punctured_full S hS side c).mp hx)
  | inr p => exact (regularChartPartial Y p).contMDiffOn_invFun.mono fun _ hx => hx.1

private def vel (i : (𝒜ₚ).Chart) (x : E) : E →L[ℝ] E :=
  (mfderiv J C₃ (bodyPoint S hS side i) x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

private def invVel (i : (𝒜ₚ).Chart) (x : E) : E →L[ℝ] E :=
  match i with
  | .inl c => BoundaryPhysicalTangentInverse.rho S hS side c x
  | .inr p => regularRho Y p x

private theorem vel_inv (i : (𝒜ₚ).Chart) (x : E) (hx : x ∈ punctured S hS side i)
    (w : E) : vel S hS side i x (invVel S hS side i x w) = w := by
  cases i with
  | inl c => exact physicalTangent_rho S hS side c x ((punctured_full S hS side c).mp hx) w
  | inr p => exact chartVelocity_regularRho Y p x hx.1 w

private theorem inv_vel (i : (𝒜ₚ).Chart) (x : E) (hx : x ∈ punctured S hS side i)
    (w : E) : invVel S hS side i x (vel S hS side i x w) = w := by
  cases i with
  | inl c => exact rho_physicalTangent S hS side c x w ((punctured_full S hS side c).mp hx)
  | inr p => exact regularRho_chartVelocity Y p x w hx.1

private theorem vel_comp (i j : (𝒜ₚ).Chart) (a : E → E) (U : Set E) (hU : IsOpen U)
    (hi : U ⊆ punctured S hS side i) (hj : Set.MapsTo a U (punctured S hS side j))
    (ha : ContDiffOn ℝ ∞ a U)
    (hp : ∀ x ∈ U, (𝒜ₚ).projection j (a x) = (𝒜ₚ).projection i x)
    {x : E} (hx : x ∈ U) (w : E) :
    vel S hS side j (a x) (fderiv ℝ a x w) = vel S hS side i x w := by
  have hEq : Set.EqOn (bodyPoint S hS side j ∘ a) (bodyPoint S hS side i) U := by
    intro y hy
    apply Subtype.ext
    exact (bodyPoint_proj S hS side j (hj hy)).trans ((hp y hy).trans
      (bodyPoint_proj S hS side i (hi hy)).symm)
  have hA : MDifferentiableAt J J a x :=
    ((ha.contDiffAt (hU.mem_nhds hx)).contMDiffAt).mdifferentiableAt (by simp)
  have hB : MDifferentiableAt J C₃ (bodyPoint S hS side j) (a x) :=
    ((bodyPoint_smooth S hS side j).contMDiffAt
      ((punctured_open S hS side j).mem_nhds (hj hx))).mdifferentiableAt (by simp)
  let z : TangentBundle J E := ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩
  have h := tangentMapWithin_congr (I := J) (I' := C₃) hEq z hx
  have ht : tangentMap J C₃ (bodyPoint S hS side j ∘ a) z =
      tangentMap J C₃ (bodyPoint S hS side i) z := by
    simpa only [tangentMapWithin,tangentMap,z,mfderivWithin_of_isOpen hU hx] using h
  rw [tangentMap_comp_at z hB hA] at ht
  have hh := congrArg (fun t : TangentBundle C₃ (Complement Y) => (t.2 : E)) ht
  have hd := congrArg (fun M : E →L[ℝ] E => M w) (mvfderiv_eq_fderiv (f := a) (x := x))
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a x))
    (mfderiv J J a x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) =
     fderiv ℝ a x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) at hd
  rw [ContinuousLinearEquiv.apply_symm_apply] at hd
  change mfderiv J C₃ (bodyPoint S hS side j) (a x)
      (mfderiv J J a x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) =
    mfderiv J C₃ (bodyPoint S hS side i) x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w) at hh
  unfold vel
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [← hd]
  exact congrArg (fun u => mfderiv J C₃ (bodyPoint S hS side j) (a x) u)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (a x)).symm_apply_apply _) |>.trans hh


private theorem endColour_cast (p q : Complement Y) (e : p = q) (b : H) :
    adjointFiberCast S.bundle (congrArg (endSlice S.completion side sliceTime) e)
      ((endColour S.bundle side sliceTime p).symm b) =
      (endColour S.bundle side sliceTime q).symm b := by
  subst q
  rw [adjointFiberCast_apply]


universe p q r

private theorem castBoundToBase {B : Type p} {X : Type q} (F : B → Type r)
    (C : ∀ {z w : B}, z = w → F z → F w)
    (Crefl : ∀ (z : B) (b : F z), C (rfl : z = z) b = b)
    (g : X → B) (f : ∀ x, F (g x))
    {x y : X} (he : x = y) {z w : B}
    (hz : z = g x) (hw : w = g y) (hzw : z = w) :
    C hzw (C hz.symm (f x)) = C hw.symm (f y) := by
  subst y
  subst z
  subst w
  simp only [Crefl]

section AbstractBundleCast
open ASDSectors
variable {G : Completion.Geometry d}

private def packetCast (E₀ : FramedSU2Bundle.{u} d G)
    {p q : ASDGeometry.Complement G} (e : p = q)
    (b : ASDAdjoint.Fiber E₀ p) : ASDAdjoint.Fiber E₀ q :=
  adjointFiberCast E₀ e b

private theorem packetCast_refl (E₀ : FramedSU2Bundle.{u} d G)
    (p : ASDGeometry.Complement G) (b : ASDAdjoint.Fiber E₀ p) :
    packetCast E₀ (rfl : p = p) b = b :=
  adjointFiberCast_apply E₀ rfl b

private def packetEndInput (E₀ : FramedSU2Bundle.{u} d G) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (z : ASDGeometry.Complement G) (h : z = endSlice G side sliceTime p) (b : H) :
    ASDAdjoint.Fiber E₀ z :=
  packetCast E₀ h.symm ((endColour E₀ side sliceTime p).symm b)

private theorem packetEndInput_cast (E₀ : FramedSU2Bundle.{u} d G) (side : Bool)
    {p q : Complement (ASDGeometry.endKnot (K := K) side)}
    (e : p = q) {z w : ASDGeometry.Complement G}
    (hz : z = endSlice G side sliceTime p) (hw : w = endSlice G side sliceTime q)
    (h : z = w) (b : H) :
    packetCast E₀ h (packetEndInput E₀ side p z hz b) = packetEndInput E₀ side q w hw b :=
  castBoundToBase (ASDAdjoint.Fiber E₀) (fun {_ _} e b => packetCast E₀ e b)
    (packetCast_refl E₀) (endSlice G side sliceTime)
    (fun p => (endColour E₀ side sliceTime p).symm b) e hz hw h


private def packetOutput (E₀ : FramedSU2Bundle.{u} d G)
    {N : ℕ} {wgt : ℝ} (C : ASDAdjoint.OrbifoldChart E₀ N wgt) (rev : Bool)
    (z : ASDAdjoint.OffAxisSource (G := G) N C.chart) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side))
    (hz : ASDAdjoint.coverPoint N C.chart z = endSlice G side sliceTime p) (b : H) : H :=
  correctedAtlasColour E₀ C rev z (packetEndInput E₀ side p (ASDAdjoint.coverPoint N C.chart z) hz b)

private theorem packetOutput_transition (E₀ : FramedSU2Bundle.{u} d G)
    {N : ℕ} {wgt : ℝ} {C C' : ASDAdjoint.OrbifoldChart E₀ N wgt}
    (F : ASDAdjoint.OrbifoldTransition E₀ C C') (rev rev' : Bool)
    (z : ASDAdjoint.OffAxisSource (G := G) N C.chart)
    (w : ASDAdjoint.OffAxisSource (G := G) N C'.chart)
    (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val)
    (hb : ASDAdjoint.coverPoint N C'.chart w = ASDAdjoint.coverPoint N C.chart z)
    (side : Bool) (p p' : Complement (ASDGeometry.endKnot (K := K) side)) (e : p = p')
    (hd : ASDAdjoint.coverPoint N C.chart z = endSlice G side sliceTime p)
    (hd' : ASDAdjoint.coverPoint N C'.chart w = endSlice G side sliceTime p') (b : H) :
    actualTransition E₀ F rev rev' z.val (packetOutput E₀ C rev z side p hd b) =
      packetOutput E₀ C' rev' w side p' hd' b := by
  let ξ := packetEndInput E₀ side p (ASDAdjoint.coverPoint N C.chart z) hd b
  have h := actualTransition_readback E₀ F rev rev' z w hz hw hb ξ
  have hg := packetEndInput_cast E₀ side e hd hd' hb.symm b
  exact h.trans (congrArg (correctedAtlasColour E₀ C' rev' w) hg)

private theorem packetOutput_deck (E₀ : FramedSU2Bundle.{u} d G)
    {N : ℕ} {wgt : ℝ} (C : ASDAdjoint.OrbifoldChart E₀ N wgt) (rev : Bool)
    (k : ℤ) (z w : ASDAdjoint.OffAxisSource (G := G) N C.chart)
    (hw : w.val = ASDAdjoint.deckCoordinates N (if rev then -k else k) z.val)
    (hb : ASDAdjoint.coverPoint N C.chart w = ASDAdjoint.coverPoint N C.chart z)
    (side : Bool) (p p' : Complement (ASDGeometry.endKnot (K := K) side)) (e : p = p')
    (hd : ASDAdjoint.coverPoint N C.chart z = endSlice G side sliceTime p)
    (hd' : ASDAdjoint.coverPoint N C.chart w = endSlice G side sliceTime p') (b : H) :
    packetOutput E₀ C rev w side p' hd' b =
      gaugeLinear (deckGauge C.ell (ASDAdjoint.deckCircle N k)) (packetOutput E₀ C rev z side p hd b) := by
  let ξ := packetEndInput E₀ side p (ASDAdjoint.coverPoint N C.chart z) hd b
  have h := correctedAtlasColour_deck E₀ C rev k z w hw hb ξ
  have hg := packetEndInput_cast E₀ side e hd hd' hb.symm b
  exact (congrArg (correctedAtlasColour E₀ C rev w) hg.symm).trans h

end AbstractBundleCast

private abbrev exactLiftPoint (c : Circle) (x : E) (hx : x ∈ regularDomain S hS side c) :=
  BoundaryActualMixedColour.coverPoint S hS side c x hx

private def exactLiftOutput (c : Circle) (x : E) (hx : x ∈ regularDomain S hS side c) (b : H) : H :=
  packetOutput S.bundle (originalChart S side c) (fullLift S hS side c).reverse
    (exactLiftPoint S hS side c x hx) side (physicalPoint S side c x)
    (coverPoint_base S hS side c x hx) b

set_option maxHeartbeats 180000 in
private theorem exactLift_colour (c : Circle) (x : E) (hx : x ∈ regularDomain S hS side c) (b : H) :
    colour S hS side c x b =
      exactLiftOutput S hS side c x hx b := by
  unfold exactLiftOutput packetOutput packetEndInput packetCast
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (colour_readback S hS side c x hx ((endColour S.bundle side sliceTime (physicalPoint S side c x)).symm b))

set_option maxHeartbeats 180000 in
private theorem fullArrow_coordColour (c c' : Circle)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    (x : E) (hx : x ∈ (fullArrow S hS side c c' F).domain) (hz : (splitModel x).2 ≠ 0)
    (b : H) :
    let y := (fullArrow S hS side c c' F).toFun x
    let hz₀ : x ∈ regularDomain S hS side c := ⟨hx.1.2,hz⟩
    let hz₁ : y ∈ regularDomain S hS side c' := fullArrow_regular S hS side c c' F hx hz
    actualTransition S.bundle F (fullLift S hS side c).reverse (fullLift S hS side c').reverse
        (lift S hS side c x) (exactLiftOutput S hS side c x hz₀ b) =
      exactLiftOutput S hS side c' y hz₁ b := by
  dsimp only
  let y := (fullArrow S hS side c c' F).toFun x
  let hz₀ : x ∈ regularDomain S hS side c := ⟨hx.1.2,hz⟩
  let hz₁ : y ∈ regularDomain S hS side c' := fullArrow_regular S hS side c c' F hx hz
  let z := exactLiftPoint S hS side c x hz₀
  let w := exactLiftPoint S hS side c' y hz₁
  have hP : physicalPoint S side c' y = physicalPoint S side c x :=
    fullArrow_physical S hS side c c' F hx hz
  have hbase : ASDAdjoint.coverPoint n (originalChart S side c').chart w =
      ASDAdjoint.coverPoint n (originalChart S side c).chart z := by
    rw [show ASDAdjoint.coverPoint n (originalChart S side c').chart w =
      endSlice S.completion side sliceTime (physicalPoint S side c' y) from coverPoint_base S hS side c' y hz₁,
      show ASDAdjoint.coverPoint n (originalChart S side c).chart z =
      endSlice S.completion side sliceTime (physicalPoint S side c x) from coverPoint_base S hS side c x hz₀,
      hP]
  exact packetOutput_transition S.bundle F
    (fullLift S hS side c).reverse (fullLift S hS side c').reverse z w
    (fullArrow_source S hS side c c' F hx) (fullArrow_lift_equation S hS side c c' F hx)
    hbase side (physicalPoint S side c x) (physicalPoint S side c' y) hP.symm
    (coverPoint_base S hS side c x hz₀) (coverPoint_base S hS side c' y hz₁) b

set_option maxHeartbeats 180000 in
private theorem fullColour_arrow (c c' : Circle)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (originalChart S side c) (originalChart S side c'))
    (x : E) (hx : x ∈ (fullArrow S hS side c c' F).domain)
    (hz : (splitModel x).2 ≠ 0) (b : H) :
    actualTransition S.bundle F (fullLift S hS side c).reverse (fullLift S hS side c').reverse
        (lift S hS side c x) (colour S hS side c x b) =
      colour S hS side c' ((fullArrow S hS side c c' F).toFun x) b := by
  let y := (fullArrow S hS side c c' F).toFun x
  let hz₀ : x ∈ regularDomain S hS side c := ⟨hx.1.2,hz⟩
  let hz₁ : y ∈ regularDomain S hS side c' := fullArrow_regular S hS side c c' F hx hz
  change _ = colour S hS side c' y b
  rw [exactLift_colour S hS side c x hz₀ b, exactLift_colour S hS side c' y hz₁ b]
  exact fullArrow_coordColour S hS side c c' F x hx hz b

private theorem bodyColor_arrow (a : (𝒜ₚ).Arrow) {x : E}
    (hx : x ∈ (𝒜ₚ).arrowDomain a) (hr : x ∈ punctured S hS side ((𝒜ₚ).sourceChart a)) (b : H) :
    overlapColour S hS side a x (bodyColor S hS side ((𝒜ₚ).sourceChart a) x b) =
      bodyColor S hS side ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a x) b := by
  cases a with
  | regular p q => rfl
  | outward c p => exact (colour S hS side c x).symm_apply_apply b
  | inward c p y hy => rfl
  | full c c' F =>
    exact fullColour_arrow S hS side c c' F x hx ((punctured_full S hS side c).mp hr).2 b


set_option maxHeartbeats 180000 in
private theorem exactDeckColour_coordinates (c : Circle) (k : ℤ) (x : E)
    (hx : x ∈ regularDomain S hS side c) (y : E) (hy : y ∈ regularDomain S hS side c)
    (hxy : y = fullDeck n hS.metric.1.ne' (k : ZMod n) x)
    (hP : physicalPoint S side c y = physicalPoint S side c x) (b : H) :
    exactLiftOutput S hS side c y hy b =
      gaugeLinear (deckGauge (originalChart S side c).ell (ASDAdjoint.deckCircle n k))
        (exactLiftOutput S hS side c x hx b) := by
  let z := exactLiftPoint S hS side c x hx
  let w := exactLiftPoint S hS side c y hy
  have hbase : ASDAdjoint.coverPoint n (originalChart S side c).chart w =
      ASDAdjoint.coverPoint n (originalChart S side c).chart z := by
    rw [show ASDAdjoint.coverPoint n (originalChart S side c).chart w =
      endSlice S.completion side sliceTime (physicalPoint S side c y) from coverPoint_base S hS side c y hy,
      show ASDAdjoint.coverPoint n (originalChart S side c).chart z =
      endSlice S.completion side sliceTime (physicalPoint S side c x) from coverPoint_base S hS side c x hx,
      hP]
  have hw : w.val = ASDAdjoint.deckCoordinates n (if (fullLift S hS side c).reverse then -k else k) z.val :=
    (congrArg (lift S hS side c) hxy).trans
      (coordinateLift_deck (data S hS side c) hS.metric.1.ne' k x hx.1)
  exact packetOutput_deck S.bundle (originalChart S side c) (fullLift S hS side c).reverse
    k z w hw hbase side (physicalPoint S side c x) (physicalPoint S side c y) hP.symm
    (coverPoint_base S hS side c x hx) (coverPoint_base S hS side c y hy) b

set_option maxHeartbeats 180000 in
private theorem fullColour_deck (c : Circle) (k : ℤ) (x : E)
    (hx : x ∈ regularDomain S hS side c) (b : H) :
    colour S hS side c (fullDeck n hS.metric.1.ne' (k : ZMod n) x) b =
      gaugeIsometry (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' (k : ZMod n)))
        (colour S hS side c x b) := by
  let y := fullDeck n hS.metric.1.ne' (k : ZMod n) x
  have hy : y ∈ regularDomain S hS side c := by
    apply (punctured_full S hS side c).mp
    refine ⟨(𝒜ₚ).deck_mem (.inl c) (k : ZMod n) x hx.1,?_⟩
    change fullProjection Y n c y ∉ Set.range Y
    rw [fullProjection_deck]
    exact ((punctured_full S hS side c).mpr hx).2
  have hP : physicalPoint S side c y = physicalPoint S side c x := by
    apply Subtype.ext
    rw [physicalPoint_coe S hS side c hy,physicalPoint_coe S hS side c hx,
      fullProjection_deck]
  have hg (v : H) :
      gaugeLinear (deckGauge (originalChart S side c).ell (ASDAdjoint.deckCircle n k)) v =
      gaugeIsometry (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' (k : ZMod n))) v :=
    (congrArg (fun ell => gaugeLinear (deckGauge ell (ASDAdjoint.deckCircle n k)) v)
      (chart_charge S side c)).trans
      (congrArg (fun p => gaugeLinear (deckGauge (charge S side) p) v)
        (deckRoot_integer n hS.metric.1.ne' k).symm)
  change colour S hS side c y b = _
  rw [exactLift_colour S hS side c y hy b]
  exact (exactDeckColour_coordinates S hS side c k x hx y hy rfl hP b).trans
    ((hg _).trans (congrArg (gaugeIsometry (deckGauge (charge S side)
      (deckRoot n hS.metric.1.ne' (k : ZMod n)))) (exactLift_colour S hS side c x hx b).symm))

private def representative (i : (𝒜ₚ).Chart) (x : E) (b : V) : V :=
  (bodyColor S hS side i x b.1,
    (bodyColor S hS side i x).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (b.2.comp (vel S hS side i x)))

private def inverseRepresentative (i : (𝒜ₚ).Chart) (x : E) (b : V) : V :=
  ((bodyColor S hS side i x).symm b.1,
    (bodyColor S hS side i x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (b.2.comp (invVel S hS side i x)))

private theorem inverse_rep (i : (𝒜ₚ).Chart) (x : E)
    (hx : x ∈ punctured S hS side i) (b : V) :
    inverseRepresentative S hS side i x (representative S hS side i x b) = b := by
  apply Prod.ext
  · exact (bodyColor S hS side i x).symm_apply_apply b.1
  · apply ContinuousLinearMap.ext
    intro w
    change (bodyColor S hS side i x).symm
      (bodyColor S hS side i x (b.2 (vel S hS side i x (invVel S hS side i x w)))) = b.2 w
    rw [vel_inv S hS side i x hx,LinearIsometryEquiv.symm_apply_apply]

private theorem rep_inverse (i : (𝒜ₚ).Chart) (x : E)
    (hx : x ∈ punctured S hS side i) (b : V) :
    representative S hS side i x (inverseRepresentative S hS side i x b) = b := by
  apply Prod.ext
  · exact (bodyColor S hS side i x).apply_symm_apply b.1
  · apply ContinuousLinearMap.ext
    intro w
    change bodyColor S hS side i x
      ((bodyColor S hS side i x).symm (b.2 (invVel S hS side i x (vel S hS side i x w)))) = b.2 w
    rw [inv_vel S hS side i x hx,LinearIsometryEquiv.apply_symm_apply]

private theorem rep_arrow (a : (𝒜ₚ).Arrow) {x : E} (hx : x ∈ (𝒜ₚ).arrowDomain a)
    (hr : x ∈ punctured S hS side ((𝒜ₚ).sourceChart a)) (b : V) :
    (T₀).overlap a x (representative S hS side ((𝒜ₚ).sourceChart a) x b) =
      representative S hS side ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a x) b := by
  let U := (𝒜ₚ).arrowDomain a ∩ punctured S hS side ((𝒜ₚ).sourceChart a)
  have hU := ((𝒜ₚ).arrowDomain_open a).inter (punctured_open S hS side ((𝒜ₚ).sourceChart a))
  have hD := vel_comp S hS side ((𝒜ₚ).sourceChart a) ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a) U hU
    inter_subset_right (fun z hz => ⟨(𝒜ₚ).arrow_mem a z hz.1, by
      change (𝒜ₚ).projection ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a z) ∉ Set.range Y
      rw [(𝒜ₚ).arrow_projection a z hz.1]
      exact hz.2.2⟩) (((𝒜ₚ).arrow_smooth a).mono inter_subset_left)
    (fun z hz => (𝒜ₚ).arrow_projection a z hz.1) (show x ∈ U from ⟨hx,hr⟩)
  have hde : ∀ w : E, (𝒜ₚ).derivative a x w = fderiv ℝ ((𝒜ₚ).arrow a) x w := by
    intro w
    have h := congrArg (fun M : E →L[ℝ] E => M w) ((𝒜ₚ).derivative_eq a x hx)
    rw [fderivWithin_of_isOpen ((𝒜ₚ).arrowDomain_open a) hx] at h
    exact h
  apply Prod.ext
  · exact bodyColor_arrow S hS side a hx hr b.1
  · apply ContinuousLinearMap.ext
    intro w
    obtain ⟨w₀,rfl⟩ := ((𝒜ₚ).derivative a x).surjective w
    rw [BoundaryActualTransport.overlap_covector S hS side a]
    change overlapColour S hS side a x (bodyColor S hS side ((𝒜ₚ).sourceChart a) x
        (b.2 (vel S hS side ((𝒜ₚ).sourceChart a) x w₀))) =
      bodyColor S hS side ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a x)
        (b.2 (vel S hS side ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a x) ((𝒜ₚ).derivative a x w₀)))
    have hdw : vel S hS side ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a x) ((𝒜ₚ).derivative a x w₀) =
        vel S hS side ((𝒜ₚ).sourceChart a) x w₀ :=
      (congrArg (vel S hS side ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a x)) (hde w₀)).trans (hD w₀)
    exact (bodyColor_arrow S hS side a hx hr _).trans
      (congrArg (fun w : E => bodyColor S hS side ((𝒜ₚ).targetChart a) ((𝒜ₚ).arrow a x) (b.2 w)) hdw.symm)

private theorem rep_deck (i : (𝒜ₚ).Chart) (g : ZMod ((𝒜ₚ).order i)) {x : E}
    (hx : x ∈ punctured S hS side i) (b : V) :
    (T₀).deck i g x (representative S hS side i x b) =
      representative S hS side i ((𝒜ₚ).deck i g x) b := by
  cases i with
  | inr p => rfl
  | inl c =>
    change ZMod n at g
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective g
    let δ := fullDeck n hS.metric.1.ne' (k : ZMod n)
    let U := punctured S hS side (.inl c)
    have hD := vel_comp S hS side (.inl c) (.inl c) δ U
      (punctured_open S hS side (.inl c)) subset_rfl
      (fun z hz => ⟨(𝒜ₚ).deck_mem (.inl c) (k : ZMod n) z hz.1, by
        change fullProjection Y n c (δ z) ∉ Set.range Y
        rw [fullProjection_deck]
        exact hz.2⟩)
      δ.contDiff.contDiffOn
      (fun z _ => fullProjection_deck Y n hS.metric.1.ne' c (k : ZMod n) z) hx
    have hc := fullColour_deck S hS side c k x ((punctured_full S hS side c).mp hx)
    apply Prod.ext
    · exact (hc b.1).symm
    · apply ContinuousLinearMap.ext
      intro w
      obtain ⟨w₀,rfl⟩ := δ.surjective w
      change (pairTransport _ δ (representative S hS side (.inl c) x b)).2 (δ w₀) = _
      rw [pairTransport_covector_pullback]
      change gaugeIsometry (deckGauge (charge S side) (deckRoot n hS.metric.1.ne' (k : ZMod n)))
          (colour S hS side c x (b.2 (vel S hS side (.inl c) x w₀))) =
        colour S hS side c (δ x) (b.2 (vel S hS side (.inl c) (δ x) (δ w₀)))
      have hd : fderiv ℝ (δ : E → E) x = δ.toContinuousLinearMap := δ.toContinuousLinearMap.hasFDerivAt.fderiv
      have he := (congrArg (fun M : E →L[ℝ] E => vel S hS side (.inl c) (δ x) (M w₀)) hd).symm.trans (hD w₀)
      exact (hc _).symm.trans (congrArg (fun w : E => colour S hS side c (δ x) (b.2 w)) he.symm)


private def invArrow (a : (𝒜ₚ).Arrow) (x : E) (b : V) : V :=
  pairTransport (overlapColour S hS side a x).symm ((𝒜ₚ).derivative a x).symm b

private theorem invArrow_forward (a : (𝒜ₚ).Arrow) (x : E) (b : V) :
    invArrow S hS side a x ((T₀).overlap a x b) = b :=
  pairTransport_inverse _ _ _

private theorem forward_invArrow (a : (𝒜ₚ).Arrow) (x : E) (b : V) :
    (T₀).overlap a x (invArrow S hS side a x b) = b :=
  pairTransport_inverse (overlapColour S hS side a x).symm ((𝒜ₚ).derivative a x).symm b

private theorem smooth_inv (U : Set E) (hU : IsOpen U) (f : E → H ≃ₗᵢ[ℝ] H)
    (hf : ContDiffOn ℝ ∞ (fun x => (f x).toContinuousLinearEquiv.toContinuousLinearMap) U) :
    ContDiffOn ℝ ∞ (fun x => (f x).symm.toContinuousLinearEquiv.toContinuousLinearMap) U := by
  intro x hx
  have h := (contDiffAt_map_inverse (f x).toContinuousLinearEquiv).comp x
    (hf.contDiffAt (hU.mem_nhds hx))
  apply h.contDiffWithinAt.congr
  · intro y _
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  · dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.inverse_equiv]
    rfl

private theorem mixed_smooth (c : Circle) :
    ContDiffOn ℝ ∞ (fun x => (colour S hS side c x).toContinuousLinearEquiv.toContinuousLinearMap)
      (regularDomain S hS side c) := by
  let a := BoundaryConnectionRestriction.endSurfacePoint (d := d) side sliceTime c
  let D := regularDomain S hS side c
  let l := lift S hS side c
  let p := physicalPoint S side c
  let e := (branchColour (fullLift S hS side c).reverse).toContinuousLinearEquiv.toContinuousLinearMap
  have h := BoundaryColourMapSmoothness.boundaryColourMap_contDiffOn S a side sliceTime l p D
    (regularDomain_open S hS side c) ((lift_smooth S hS side c).mono inter_subset_left)
    (physicalPoint_smooth S hS side c) (fun x hx => lift_offAxis S hS side c hx)
    (fun x hx => physical_square S hS side c hx)
  have he : ContDiffOn ℝ ∞ (fun _ : E => e) D := contDiffOn_const
  refine (he.clm_comp h).congr ?_
  intro x hx
  rw [BoundaryColourMapSmoothness.boundaryColourMap_eq S a side sliceTime l p x
    (lift_offAxis S hS side c hx) (coverPoint_base S hS side c x hx),
    colour_eq S hS side c x hx]
  rfl

private theorem outward_regular (c : Circle) (p : Complement Y) {x : E}
    (hx : x ∈ (outward S hS side c p).domain) :
    x ∈ regularDomain S hS side c := ⟨hx.1.2,hx.1.1.1.2⟩

private theorem overlap_inverse_smooth (a : (𝒜ₚ).Arrow) :
    ContDiffOn ℝ ∞
      (fun x => (overlapColour S hS side a x).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      ((𝒜ₚ).arrowDomain a) := by
  cases a with
  | regular p q =>
    change ContDiffOn ℝ ∞ (fun _ : E => ContinuousLinearMap.id ℝ H) _
    exact contDiffOn_const
  | full c c' F =>
    exact (actualTransition_inverse_smooth S.bundle F _ _).comp
      ((lift_smooth S hS side c).mono (fun _ hx => hx.1.2))
      (fun _ hx => fullArrow_source S hS side c c' F hx)
  | outward c p =>
    exact (mixed_smooth S hS side c).mono fun _ hx => outward_regular S hS side c p hx
  | inward c p z hz =>
    exact (smooth_inv (regularDomain S hS side c) (regularDomain_open S hS side c)
      (colour S hS side c) (mixed_smooth S hS side c)).comp
      ((𝒜ₚ).arrow_smooth (.inward c p z hz))
      (fun _ hx => outward_regular S hS side c p hx.1.2)

private theorem arrowD_smooth (a : (𝒜ₚ).Arrow) :
    ContDiffOn ℝ ∞ (fun x => ((𝒜ₚ).derivative a x).toContinuousLinearMap) ((𝒜ₚ).arrowDomain a) := by
  have h : ContDiffOn ℝ ∞ (fun x : E => fderiv ℝ ((𝒜ₚ).arrow a : E → E) x) ((𝒜ₚ).arrowDomain a) :=
    ((𝒜ₚ).arrow_smooth a).fderiv_of_isOpen ((𝒜ₚ).arrowDomain_open a) (by simp)
  refine h.congr ?_
  intro x hx
  exact ((𝒜ₚ).derivative_eq a x hx).trans (fderivWithin_of_isOpen ((𝒜ₚ).arrowDomain_open a) hx)

private theorem invArrow_smooth (a : (𝒜ₚ).Arrow) (f : E → V)
    (hf : ContDiffOn ℝ ∞ f ((𝒜ₚ).arrowDomain a)) :
    ContDiffOn ℝ ∞ (fun x => invArrow S hS side a x (f x)) ((𝒜ₚ).arrowDomain a) := by
  have hG := overlap_inverse_smooth S hS side a
  have hD := arrowD_smooth S hS side a
  exact (hG.clm_apply hf.fst).prodMk (hG.clm_comp (hf.snd.clm_comp hD))

private theorem punctured_extend (j : (𝒜ₚ).Chart) (U : Set E) (hU : IsOpen U)
    (hJ : U ⊆ (𝒜ₚ).domain j) {f g : E → V} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ x ∈ U, x ∈ punctured S hS side j → f x = g x)
    {x : E} (hx : x ∈ U) : f x = g x := by
  cases j with
  | inr p => exact he x hx ((punctured_reg S hS side p).mpr (hJ hx))
  | inl c =>
    apply Prod.ext
    · exact continuous_eq_of_offAxis hU hf.fst hg.fst
        (fun z hz hz' => congrArg Prod.fst (he z hz
          ((punctured_full S hS side c).mpr ⟨hJ hz,hz'⟩))) hx
    · apply ContinuousLinearMap.ext
      intro w
      have h1 := (ContinuousLinearMap.apply ℝ H w).continuous.comp_continuousOn hf.snd
      have h2 := (ContinuousLinearMap.apply ℝ H w).continuous.comp_continuousOn hg.snd
      exact continuous_eq_of_offAxis hU h1 h2
        (fun z hz hz' => congrArg (fun b : V => b.2 w) (he z hz
          ((punctured_full S hS side c).mpr ⟨hJ hz,hz'⟩))) hx



set_option maxHeartbeats 400000 in
private theorem compactPacketGlue
    (Aa : NativeAtlasData S3) (Ta : NativeLinearTransport Aa (fun _ => V))
    (zone : Set S3)
    (rep ire : Aa.Chart → Aa.Model → V → V)
    (back : Aa.Arrow → Aa.Model → V → V)
    (rep0 : ∀ j x, rep j x 0 = 0)
    (repInv : ∀ j x, x ∈ Aa.domain j ∩ Aa.projection j ⁻¹' zone → ∀ b, rep j x (ire j x b) = b)
    (backFwd : ∀ a x b, back a x (Ta.overlap a x b) = b)
    (fwdBack : ∀ a x b, Ta.overlap a x (back a x b) = b)
    (repArr : ∀ a {x}, x ∈ Aa.arrowDomain a →
      x ∈ Aa.domain (Aa.sourceChart a) ∩ Aa.projection (Aa.sourceChart a) ⁻¹' zone →
      ∀ b, Ta.overlap a x (rep (Aa.sourceChart a) x b) = rep (Aa.targetChart a) (Aa.arrow a x) b)
    (repDeck : ∀ j g {x}, x ∈ Aa.domain j ∩ Aa.projection j ⁻¹' zone →
      ∀ b, Ta.deck j g x (rep j x b) = rep j (Aa.deck j g x) b)
    (backSmooth : ∀ a (f : Aa.Model → V), ContDiffOn ℝ ∞ f (Aa.arrowDomain a) →
      ContDiffOn ℝ ∞ (fun x => back a x (f x)) (Aa.arrowDomain a))
    (deckFiberSmooth : ∀ j g (f : Aa.Model → V), ContDiffOn ℝ ∞ f (Aa.domain j) →
      ContDiffOn ℝ ∞ (fun x => Ta.deck j g x (f x)) (Aa.domain j))
    (extend : ∀ j (U : Set Aa.Model), IsOpen U → U ⊆ Aa.domain j →
      ∀ {f g : Aa.Model → V}, ContinuousOn f U → ContinuousOn g U →
      (∀ x ∈ U, x ∈ Aa.domain j ∩ Aa.projection j ⁻¹' zone → f x = g x) →
      ∀ {x}, x ∈ U → f x = g x)
    (liftAll : ∀ i j (x y : Aa.Model), x ∈ Aa.domain i → y ∈ Aa.domain j →
      Aa.projection i x = Aa.projection j y →
      ∃ a : Aa.Arrow, Aa.sourceChart a = i ∧ Aa.targetChart a = j ∧
        x ∈ Aa.arrowDomain a ∧ Aa.arrow a x = y)
    (back0 : ∀ a x, back a x 0 = 0)
    (i : Aa.Chart) (Q : Set Aa.Model) (hQ : IsCompact Q) (hQD : Q ⊆ Aa.domain i)
    (v : Aa.Model → V) (hv : ContDiff ℝ ∞ v) (hs : tsupport v ⊆ Q)
    (hDeck : ∀ (g : ZMod (Aa.order i)) (x : Aa.Model), x ∈ Aa.domain i →
      v (Aa.deck i g x) = Ta.deck i g x (v x)) :
    ∃ f : NativeCompactCore.RawFamily Aa (fun _ => V),
      NativeCompactCore.Smooth Aa (fun _ => V) f ∧
      NativeCompactCore.Compatible Aa (fun _ => V) Ta f ∧
      NativeCompactCore.ZeroOutside Aa (fun _ => V) f ∧
      f i = v ∧ ∀ j x, x ∈ Aa.domain j → Aa.projection j x ∉ Aa.projection i '' Q → f j x = 0 := by
  classical
  let zoneAt (j : Aa.Chart) := Aa.domain j ∩ Aa.projection j ⁻¹' zone
  let P : Set S3 := Aa.projection i '' Q
  have hP : IsCompact P := hQ.image_of_continuousOn ((Aa.projection_continuous i).mono hQD)
  have hzero : ∀ x : Aa.Model, x ∉ Q → v x = 0 := by
    intro x hx
    by_contra hn
    exact hx (hs (subset_closure hn))
  have hbaseExists : ∀ p ∈ P, ∃ y ∈ Q, Aa.projection i y = p := fun _ hp => hp
  let b : S3 → V := fun p => if hp : p ∈ P then
    ire i (Classical.choose (hbaseExists p hp))
      (v (Classical.choose (hbaseExists p hp))) else 0
  have b_zero (p : S3) (hp : p ∉ P) : b p = 0 := dif_neg hp
  have b_agrees (x : Aa.Model) (hx : x ∈ zoneAt i) :
      rep i x (b (Aa.projection i x)) = v x := by
    by_cases hp : Aa.projection i x ∈ P
    · let y := Classical.choose (hbaseExists (Aa.projection i x) hp)
      have hY := Classical.choose_spec (hbaseExists (Aa.projection i x) hp)
      have hy : y ∈ zoneAt i := by
        refine ⟨hQD hY.1,?_⟩
        change Aa.projection i y ∈ zone
        rw [hY.2]
        exact hx.2
      obtain ⟨g,hg⟩ := (Aa.projection_fibres i y x hy.1 hx.1).mp hY.2
      have hb : b (Aa.projection i x) = ire i y (v y) := dif_pos hp
      calc
        _ = rep i x (ire i y (v y)) := congrArg (rep i x) hb
        _ = rep i (Aa.deck i g y) (ire i y (v y)) := congrArg (fun z => rep i z (ire i y (v y))) hg.symm
        _ = Ta.deck i g y (rep i y (ire i y (v y))) := (repDeck i g hy _).symm
        _ = Ta.deck i g y (v y) := congrArg (Ta.deck i g y) (repInv i y hy (v y))
        _ = v (Aa.deck i g y) := (hDeck g y hy.1).symm
        _ = v x := congrArg v hg
    · have hxQ : x ∉ Q := fun h => hp ⟨x,h,rfl⟩
      rw [b_zero _ hp, hzero x hxQ]
      exact rep0 _ _
  let IsArrowTo (j : Aa.Chart) (x : Aa.Model) (a : Aa.Arrow) : Prop :=
    Aa.sourceChart a = j ∧ Aa.targetChart a = i ∧ x ∈ Aa.arrowDomain a ∧ Aa.arrow a x ∈ Q
  have chooseArrow : ∀ (j : Aa.Chart) (x : Aa.Model), x ∈ Aa.domain j ∧ Aa.projection j x ∈ P →
      ∃ a : Aa.Arrow, IsArrowTo j x a := by
    intro j x hx
    obtain ⟨y,hy,he⟩ := hbaseExists _ hx.2
    obtain ⟨a,h1,h2,h3,h4⟩ := liftAll j i x y hx.1 (hQD hy) he.symm
    exact ⟨a,h1,h2,h3,by simpa only [h4] using hy⟩
  let f : Aa.Chart → Aa.Model → V := fun j x =>
    if hx : x ∈ Aa.domain j ∧ Aa.projection j x ∈ P then
      let a := Classical.choose (chooseArrow j x hx)
      back a x (v (Aa.arrow a x))
    else 0
  let localPacket (a : Aa.Arrow) : Aa.Model → V := fun x =>
    back a x (v (Aa.arrow a x))
  have pSmooth (a : Aa.Arrow) : ContDiffOn ℝ ∞ (localPacket a) (Aa.arrowDomain a) :=
    backSmooth a _ (hv.comp_contDiffOn (Aa.arrow_smooth a))
  have local_offAxis (a : Aa.Arrow) (ht : Aa.targetChart a = i) {x : Aa.Model}
      (hx : x ∈ Aa.arrowDomain a) (hr : x ∈ zoneAt (Aa.sourceChart a)) :
      localPacket a x =
        rep (Aa.sourceChart a) x (b (Aa.projection (Aa.sourceChart a) x)) := by
    have hp := Aa.arrow_projection a x hx
    have hm := Aa.arrow_mem a x hx
    rw [ht] at hp hm
    have hR : Aa.arrow a x ∈ zoneAt i := by
      refine ⟨hm,?_⟩
      change Aa.projection i (Aa.arrow a x) ∈ zone
      rw [hp]
      exact hr.2
    have hv' := b_agrees (Aa.arrow a x) hR
    rw [hp] at hv'
    change back a x (v (Aa.arrow a x)) = _
    rw [← hv', ← ht, ← repArr a hx hr, backFwd]
  have f_offAxis (j : Aa.Chart) (x : Aa.Model) (hx : x ∈ zoneAt j) :
      f j x = rep j x (b (Aa.projection j x)) := by
    by_cases hp : Aa.projection j x ∈ P
    · let ha := And.intro hx.1 hp
      let a := Classical.choose (chooseArrow j x ha)
      have hspec := Classical.choose_spec (chooseArrow j x ha)
      have hf : f j x = localPacket a x := dif_pos ha
      rw [hf]
      apply (local_offAxis a hspec.2.1 hspec.2.2.1 (hspec.1.symm ▸ hx)).trans
      rw [hspec.1]
    · have hf : f j x = 0 := dif_neg (fun h => hp h.2)
      rw [hf,b_zero _ hp]
      exact (rep0 _ _).symm
  have f_local (a : Aa.Arrow) (ht : Aa.targetChart a = i) (x : Aa.Model)
      (hx : x ∈ Aa.arrowDomain a) :
      f (Aa.sourceChart a) x = localPacket a x := by
    by_cases hp : Aa.projection (Aa.sourceChart a) x ∈ P
    · let ha := And.intro (Aa.arrowDomain_subset a hx) hp
      let c := Classical.choose (chooseArrow (Aa.sourceChart a) x ha)
      have hc := Classical.choose_spec (chooseArrow (Aa.sourceChart a) x ha)
      have hf : f (Aa.sourceChart a) x = localPacket c x := dif_pos ha
      rw [hf]
      let U := Aa.arrowDomain a ∩ Aa.arrowDomain c
      apply extend (Aa.sourceChart a) U
        ((Aa.arrowDomain_open a).inter (Aa.arrowDomain_open c))
        (fun _ hz => Aa.arrowDomain_subset a hz.1)
        ((pSmooth c).continuousOn.mono inter_subset_right)
        ((pSmooth a).continuousOn.mono inter_subset_left) ?_ (show x ∈ U from ⟨hx,hc.2.2.1⟩)
      intro z hz hr
      rw [local_offAxis c hc.2.1 hz.2 (hc.1.symm ▸ hr), hc.1,
        local_offAxis a ht hz.1 hr]
    · have hf : f (Aa.sourceChart a) x = 0 := dif_neg (fun h => hp h.2)
      have hx' : Aa.arrow a x ∉ Q := by
        intro h
        apply hp
        exact ⟨Aa.arrow a x,h,(ht ▸ Aa.arrow_projection a x hx)⟩
      rw [hf]
      change 0 = back a x (v (Aa.arrow a x))
      rw [hzero _ hx']
      exact (back0 _ _).symm
  have fSmooth (j : Aa.Chart) : ContDiffOn ℝ ∞ (f j) (Aa.domain j) := by
    intro x hx
    by_cases hp : Aa.projection j x ∈ P
    · obtain ⟨a,ha,hb,hc,hd⟩ := chooseArrow j x ⟨hx,hp⟩
      have hN : f j =ᶠ[𝓝 x] localPacket a := by
        filter_upwards [(Aa.arrowDomain_open a).mem_nhds hc] with y hy
        simpa only [ha] using f_local a hb y hy
      exact (((pSmooth a).contDiffAt ((Aa.arrowDomain_open a).mem_nhds hc)).congr_of_eventuallyEq
        hN).contDiffWithinAt
    · have hU : IsOpen (Aa.domain j ∩ Aa.projection j ⁻¹' Pᶜ) :=
        (Aa.projection_continuous j).isOpen_inter_preimage (Aa.domain_open j) hP.isClosed.isOpen_compl
      have hE : f j =ᶠ[𝓝 x] fun _ => (0 : V) := by
        filter_upwards [hU.mem_nhds (show x ∈ Aa.domain j ∩ Aa.projection j ⁻¹' Pᶜ from ⟨hx,hp⟩)]
          with y hy
        exact dif_neg (fun h => hy.2 h.2)
      exact ((contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq hE).contDiffWithinAt
  have fDeck (j : Aa.Chart) (g : ZMod (Aa.order j)) (x : Aa.Model) (hx : x ∈ Aa.domain j) :
      f j (Aa.deck j g x) = Ta.deck j g x (f j x) := by
    have rhsSmooth := deckFiberSmooth j g (f j) (fSmooth j)
    apply extend j (Aa.domain j) (Aa.domain_open j) subset_rfl
      (((fSmooth j).comp (Aa.deck_smooth j g) (Aa.deck_mem j g)).continuousOn)
      rhsSmooth.continuousOn ?_ hx
    intro z hz hr
    have hm : Aa.deck j g z ∈ zoneAt j := by
      refine ⟨Aa.deck_mem j g z hz,?_⟩
      change Aa.projection j (Aa.deck j g z) ∈ zone
      rw [Aa.deck_projection j g z hz]
      exact hr.2
    simp only [Function.comp_apply]
    rw [f_offAxis j _ hm, f_offAxis j _ hr, Aa.deck_projection j g z hz,
      repDeck j g hr]
  have fArrow (a : Aa.Arrow) (x : Aa.Model) (hx : x ∈ Aa.arrowDomain a) :
      f (Aa.targetChart a) (Aa.arrow a x) = Ta.overlap a x (f (Aa.sourceChart a) x) := by
    have he : back a x (f (Aa.targetChart a) (Aa.arrow a x)) =
        f (Aa.sourceChart a) x := by
      apply extend (Aa.sourceChart a) (Aa.arrowDomain a)
        (Aa.arrowDomain_open a) (Aa.arrowDomain_subset a)
        (backSmooth a _
          ((fSmooth (Aa.targetChart a)).comp (Aa.arrow_smooth a) (Aa.arrow_mem a))).continuousOn
        ((fSmooth (Aa.sourceChart a)).continuousOn.mono (Aa.arrowDomain_subset a)) ?_ hx
      intro z hz hr
      have hm : Aa.arrow a z ∈ zoneAt (Aa.targetChart a) := by
        refine ⟨Aa.arrow_mem a z hz,?_⟩
        change Aa.projection (Aa.targetChart a) (Aa.arrow a z) ∈ zone
        rw [Aa.arrow_projection a z hz]
        exact hr.2
      simp only [Function.comp_apply]
      rw [f_offAxis _ _ hm, f_offAxis _ _ hr, Aa.arrow_projection a z hz,
        ← repArr a hz hr, backFwd]
    rw [← he, fwdBack]
  have fOutside (j : Aa.Chart) (x : Aa.Model) (hx : x ∉ Aa.domain j) : f j x = 0 :=
    dif_neg (fun h => hx h.1)
  have fSupport (j : Aa.Chart) (x : Aa.Model) (_ : x ∈ Aa.domain j) (hx : Aa.projection j x ∉ P) :
      f j x = 0 := dif_neg (fun h => hx h.2)
  have fOwn : f i = v := by
    funext x
    by_cases hx : x ∈ Aa.domain i
    · apply extend i (Aa.domain i) (Aa.domain_open i) subset_rfl
        (fSmooth i).continuousOn hv.continuous.continuousOn ?_ hx
      intro y hy hr
      rw [f_offAxis i y hr, b_agrees y hr]
    · rw [fOutside _ _ hx, hzero x (fun h => hx (hQD h))]
  exact ⟨f,fSmooth,⟨fDeck,fArrow⟩,fOutside,fOwn,fSupport⟩

set_option maxHeartbeats 350000 in
theorem exists_originalBoundaryCore_ofCompactDeckPacket
    {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    let A := BoundaryActualAtlas.atlas S hS side
    let T := BoundaryActualTransport.transport S hS side
    ∀ (i : A.Chart) (Q : Set BoundaryI01Atlas.E3)
      (hQ : IsCompact Q) (hQD : Q ⊆ A.domain i)
      (v : BoundaryI01Atlas.E3 → BoundaryActualTransport.Fiber)
      (hv : ContDiff ℝ ∞ v) (hs : tsupport v ⊆ Q)
      (hDeck : ∀ (g : ZMod (A.order i)) (x : BoundaryI01Atlas.E3), x ∈ A.domain i →
        v (A.deck i g x) = T.deck i g x (v x)),
      ∃ u : BoundaryActualCore.Core S hS side, u.val i = v ∧
        ∀ (j : A.Chart) (x : BoundaryI01Atlas.E3), x ∈ A.domain j →
          A.projection j x ∉ A.projection i '' Q → u.val j x = 0 := by
  classical
  dsimp only
  intro i Q hQ hQD v hv hs hDeck
  let Aa := BoundaryActualAtlas.atlas S hS side
  let Ta := BoundaryActualTransport.transport S hS side
  have deckSmooth (j : Aa.Chart) (g : ZMod (Aa.order j)) (f : E → V)
      (hf : ContDiffOn ℝ ∞ f (Aa.domain j)) :
      ContDiffOn ℝ ∞ (fun x => Ta.deck j g x (f x)) (Aa.domain j) := by
    cases j with
    | inl c => exact (pairTransport _ _).contDiff.comp_contDiffOn hf
    | inr p => exact hf
  have hzero (j : Aa.Chart) (x : E) : representative S hS side j x 0 = 0 := by
    apply Prod.ext
    · exact (bodyColor S hS side j x).map_zero
    · apply ContinuousLinearMap.ext
      intro w
      change bodyColor S hS side j x ((0 : E →L[ℝ] H) (vel S hS side j x w)) = 0
      rw [ContinuousLinearMap.zero_apply, map_zero]
  have izero (a : Aa.Arrow) (x : E) : invArrow S hS side a x 0 = 0 :=
    map_zero _
  obtain ⟨f,hf,hc,hz,he,hSupport⟩ := compactPacketGlue Aa Ta
    (Set.range (ASDGeometry.endKnot (K := K) side))ᶜ
    (representative S hS side) (inverseRepresentative S hS side) (invArrow S hS side)
    hzero (rep_inverse S hS side) (invArrow_forward S hS side)
    (forward_invArrow S hS side) (rep_arrow S hS side) (rep_deck S hS side)
    (invArrow_smooth S hS side) deckSmooth (punctured_extend S hS side)
    (lift_complete S hS side) izero i Q hQ hQD v hv hs hDeck
  exact ⟨BoundaryActualCore.ofFamily S hS side f hf hc hz,he,hSupport⟩

end KnotHolonomy.ContractRevision20261125.P003.P038BoundaryCompactPacket

#check KnotHolonomy.ContractRevision20261125.P003.P038BoundaryCompactPacket.exists_originalBoundaryCore_ofCompactDeckPacket
#print axioms KnotHolonomy.ContractRevision20261125.P003.P038BoundaryCompactPacket.exists_originalBoundaryCore_ofCompactDeckPacket
