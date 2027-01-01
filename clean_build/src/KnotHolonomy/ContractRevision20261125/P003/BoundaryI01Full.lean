import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullCore
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas

/-!
Literal full-chart scalar and cotangent coefficients of the original native
core. The inverse-chart differential appears explicitly. Smoothness includes
every axis point; the exterior extension is exactly zero as required by I01.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Full
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry SingularAnalysis SU2HilbertTrace FixedCone CompatibleCover
open BoundaryI01Atlas BoundaryFullCore

abbrev E3 := BoundaryI01Atlas.E3
abbrev Fiber := HilbertSU2 × (E3 →L[ℝ] HilbertSU2)

def fullScalar {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (s : Circle) (x : E3) : HilbertSU2 := cover u ((fullChart s).symm x) 0

def fullCovector {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (s : Circle) (x : E3) : E3 →L[ℝ] HilbertSU2 :=
  (fullCovectorCLM K ((fullChart s).symm x) (cover u ((fullChart s).symm x))).comp
    ((mfderiv 𝓘(ℝ,E3) sourceModel (fullChart s).symm x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)

def fullCoefficients {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (s : Circle) (x : E3) : Fiber := (fullScalar u s x, fullCovector u s x)

theorem fullScalar_contDiffOn {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (s : Circle) :
    ContDiffOn ℝ ∞ (fullScalar u s) (fullChartDomain K s) := by
  exact ((core_fullScalar_contMDiffOn u).comp
    ((fullChart_symm_contMDiffOn s).mono inter_subset_left)
    (fun _ hx => fullChartDomain_lift K s hx)).contDiffOn

theorem fullCovector_eval_contMDiffOn {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (s : Circle) (w : E3) :
    ContMDiffOn 𝓘(ℝ,E3) 𝓘(ℝ,HilbertSU2) ∞
      (fun x => fullCovector u s x w) (fullChartDomain K s) := by
  have ht := (fullChart_symm_contMDiffOn s).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (fullChart s).open_target.uniqueMDiffOn
  have hw : ContMDiff 𝓘(ℝ,E3) 𝓘(ℝ,E3).tangent ∞
      (fun x : E3 => (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
        TangentBundle 𝓘(ℝ,E3) E3)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    change ContDiff ℝ ∞ (fun _ : E3 => w)
    exact contDiff_const
  have hmap := (ht.comp hw.contMDiffOn (fun _ hx => hx)).mono
    (show fullChartDomain K s ⊆ (fullChart s).target from inter_subset_left)
  have h := (core_fullCovector_contMDiffOn u).comp hmap (fun x hx =>
    (show (fullChart s).symm x ∈ fullDomain K from hx.2))
  apply h.congr
  intro x hx
  change fullCovectorCLM K ((fullChart s).symm x) (cover u ((fullChart s).symm x))
      ((mfderiv 𝓘(ℝ,E3) sourceModel (fullChart s).symm x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) =
    BoundaryFullCore.fullCovector K ((fullChart s).symm x)
      (cover u ((fullChart s).symm x))
      ((mfderivWithin 𝓘(ℝ,E3) sourceModel (fullChart s).symm (fullChart s).target x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
  rw [mfderivWithin_of_isOpen (fullChart s).open_target hx.1]
  exact (fullCovectorCLM_apply K ((fullChart s).symm x)
    (cover u ((fullChart s).symm x)) _)

theorem fullCovector_contDiffOn {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (s : Circle) :
    ContDiffOn ℝ ∞ (fullCovector u s) (fullChartDomain K s) := by
  intro x hx
  have hc : ContMDiffAt 𝓘(ℝ,E3) 𝓘(ℝ,E3 →L[ℝ] HilbertSU2) ∞ (fullCovector u s) x :=
    contMDiffAt_clm_apply_iff.mpr (fun w =>
      (fullCovector_eval_contMDiffOn u s w).contMDiffAt
        ((fullChartDomain_open K s).mem_nhds hx))
  exact hc.contDiffAt.contDiffWithinAt

theorem fullCoefficients_contDiffOn {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (s : Circle) :
    ContDiffOn ℝ ∞ (fullCoefficients u s) (fullChartDomain K s) :=
  (fullScalar_contDiffOn u s).prodMk (fullCovector_contDiffOn u s)

def fullFamily {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (s : Circle) (x : E3) : Fiber := by
  classical
  exact if x ∈ fullChartDomain K s then fullCoefficients u s x else 0

theorem fullFamily_eq {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (s : Circle) {x : E3} (hx : x ∈ fullChartDomain K s) :
    fullFamily u s x = fullCoefficients u s x := by
  simp only [fullFamily, if_pos hx]

theorem fullFamily_zeroOutside {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (s : Circle) {x : E3} (hx : x ∉ fullChartDomain K s) :
    fullFamily u s x = 0 := by
  simp only [fullFamily, if_neg hx]

theorem fullFamily_contDiffOn {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (s : Circle) :
    ContDiffOn ℝ ∞ (fullFamily u s) (fullChartDomain K s) :=
  (fullCoefficients_contDiffOn u s).congr (fun _ hx => fullFamily_eq u s hx)

theorem sourceRotation_mfderiv (c : Circle) (x : Source) (v : TangentSpace sourceModel x) :
    mfderiv sourceModel sourceModel (sourceRotation c) x v = (v.1, normalRotation c v.2) := by
  have hR : ContMDiff 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E2)
      𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E2) ∞ (normalRotation c) :=
    (normalRotation c).toContinuousLinearEquiv.contDiff.contMDiff
  change mfderiv sourceModel sourceModel (Prod.map (id : Circle → Circle) (normalRotation c)) x v = _
  rw [mfderiv_prodMap mdifferentiableAt_id
    ((hR.mdifferentiable (by simp)) x.2),
    mfderiv_id, mfderiv_eq_fderiv]
  change (v.1, fderiv ℝ (normalRotation c) x.2 v.2) = _
  rw [(normalRotation_hasFDerivAt c x.2).fderiv]
  rfl

theorem nativeCovector_deck {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (c : Circle) (hc : c^n = 1) (x : Source)
    (hx : x ∈ fullDomain K) (v : TangentSpace sourceModel x) :
    fullCovectorCLM K (sourceRotation c x) (cover u (sourceRotation c x))
        (mfderiv sourceModel sourceModel (sourceRotation c) x v) =
      gaugeLinear (deckGauge ell c) (fullCovectorCLM K x (cover u x) v) := by
  rw [fullCovectorCLM_apply, fullCovectorCLM_apply, sourceRotation_mfderiv]
  exact (core_deck u c hc x hx).2 (fullTangentCoordinates K x v)

theorem fullFull_points (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s t : Circle) (g : ZMod n) {x : E3}
    (hx : x ∈ (fullFullArrow K n hn s t g).domain) :
    (fullChart t).symm ((fullFullArrow K n hn s t g).toFun x) =
      sourceRotation (deckRoot n hn g) ((fullChart s).symm x) := by
  have ht : sourceRotation (deckRoot n hn g) ((fullChart s).symm x) ∈
      (fullChart t).source := hx.1.2.2
  exact (fullChart t).left_inv ht

theorem coordinateTangentMap_arrow {K : Representative} {n : ℕ} (a : ActualArrow K n)
    {x : E3} (hx : x ∈ a.domain) (w : E3) :
    tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun
      (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ : TangentBundle 𝓘(ℝ,E3) E3) =
    (⟨a.toFun x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) (a.toFun x)).symm
      (arrowDerivative a x w)⟩ : TangentBundle 𝓘(ℝ,E3) E3) := by
  refine Bundle.TotalSpace.ext (by rfl) ?_
  apply heq_of_eq
  change mfderiv 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w) = _
  rw [mfderiv_eq_fderiv]
  have hd := congrArg (fun L : E3 →L[ℝ] E3 => L w) (arrowDerivative_eq a x hx)
  rw [fderivWithin_of_isOpen a.domain_open hx] at hd
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
    congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a.toFun x)).symm hd.symm

/-- The full-chart chain rule is an equality of actual tangent-bundle points;
all native base-point casts are therefore retained. -/
theorem fullFull_tangentMap (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s t : Circle) (g : ZMod n) {x : E3}
    (hx : x ∈ (fullFullArrow K n hn s t g).domain) (w : E3) :
    tangentMap 𝓘(ℝ,E3) sourceModel (fullChart t).symm
      (⟨(fullFullArrow K n hn s t g).toFun x,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((fullFullArrow K n hn s t g).toFun x)).symm
          (arrowDerivative (fullFullArrow K n hn s t g) x w)⟩ : TangentBundle 𝓘(ℝ,E3) E3) =
    tangentMap sourceModel sourceModel (sourceRotation (deckRoot n hn g))
      (tangentMap 𝓘(ℝ,E3) sourceModel (fullChart s).symm
        (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
          TangentBundle 𝓘(ℝ,E3) E3)) := by
  let a := fullFullArrow K n hn s t g
  have hxt : a.toFun x ∈ (fullChart t).target := (a.mapsTo hx).1
  have htd : MDifferentiableAt 𝓘(ℝ,E3) sourceModel (fullChart t).symm (a.toFun x) :=
    ((fullChart_symm_contMDiffOn t).contMDiffAt
      ((fullChart t).open_target.mem_nhds hxt)).mdifferentiableAt (by simp)
  have had : MDifferentiableAt 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun x :=
    (a.localDiffeomorph x hx).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt 𝓘(ℝ,E3) sourceModel (fullChart s).symm x :=
    ((fullChart_symm_contMDiffOn s).contMDiffAt
      ((fullChart s).open_target.mem_nhds hx.2.1)).mdifferentiableAt (by simp)
  have hrd : MDifferentiableAt sourceModel sourceModel (sourceRotation (deckRoot n hn g))
      ((fullChart s).symm x) :=
    (sourceRotation (deckRoot n hn g)).contMDiff.mdifferentiable (by simp) _
  let z : TangentBundle 𝓘(ℝ,E3) E3 :=
    ⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩
  have h := tangentMapWithin_congr (I := 𝓘(ℝ,E3)) (I' := sourceModel)
    (s := a.domain) (f := (fullChart t).symm ∘ a.toFun)
    (f₁ := sourceRotation (deckRoot n hn g) ∘ (fullChart s).symm)
    (fun _ hy => fullFull_points K n hn s t g hy) z hx
  have ht : tangentMap 𝓘(ℝ,E3) sourceModel ((fullChart t).symm ∘ a.toFun) z =
      tangentMap 𝓘(ℝ,E3) sourceModel
        (sourceRotation (deckRoot n hn g) ∘ (fullChart s).symm) z := by
    simpa only [tangentMapWithin, tangentMap, z,
      mfderivWithin_of_isOpen a.domain_open hx] using h
  rw [tangentMap_comp_at z htd had, tangentMap_comp_at z hrd hsd] at ht
  change tangentMap 𝓘(ℝ,E3) sourceModel (fullChart t).symm
      (tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun z) = _ at ht
  rw [show tangentMap 𝓘(ℝ,E3) 𝓘(ℝ,E3) a.toFun z = _ from
    coordinateTangentMap_arrow a hx w] at ht
  exact ht

theorem fullFull_scalar {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (hn : n ≠ 0) (s t : Circle) (g : ZMod n) {x : E3}
    (hx : x ∈ (fullFullArrow K n hn s t g).domain) :
    fullScalar u t ((fullFullArrow K n hn s t g).toFun x) =
      gaugeLinear (deckGauge ell (deckRoot n hn g)) (fullScalar u s x) := by
  unfold fullScalar
  rw [fullFull_points K n hn s t g hx]
  exact (core_deck u (deckRoot n hn g) (deckRoot_pow n hn g)
    ((fullChart s).symm x) hx.2.2).1

theorem fullFull_covector_pullback {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (hn : n ≠ 0) (s t : Circle) (g : ZMod n) {x : E3}
    (hx : x ∈ (fullFullArrow K n hn s t g).domain) (v : E3) :
    fullCovector u t ((fullFullArrow K n hn s t g).toFun x)
        (arrowDerivative (fullFullArrow K n hn s t g) x v) =
      gaugeLinear (deckGauge ell (deckRoot n hn g)) (fullCovector u s x v) := by
  have h := congrArg (fun z : TangentBundle sourceModel Source =>
    fullCovectorCLM K z.proj (cover u z.proj) z.2)
      (fullFull_tangentMap K n hn s t g hx v)
  exact h.trans (nativeCovector_deck u (deckRoot n hn g) (deckRoot_pow n hn g)
    ((fullChart s).symm x) hx.2.2 _)

theorem fullFull_covector {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (hn : n ≠ 0) (s t : Circle) (g : ZMod n) {x : E3}
    (hx : x ∈ (fullFullArrow K n hn s t g).domain) :
    fullCovector u t ((fullFullArrow K n hn s t g).toFun x) =
      (gaugeIsometry (deckGauge ell (deckRoot n hn g))).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fullCovector u s x).comp
          (arrowDerivative (fullFullArrow K n hn s t g) x).symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro w
  have h := fullFull_covector_pullback u hn s t g hx
    ((arrowDerivative (fullFullArrow K n hn s t g) x).symm w)
  change fullCovector u t ((fullFullArrow K n hn s t g).toFun x) w =
    gaugeLinear (deckGauge ell (deckRoot n hn g))
      (fullCovector u s x ((arrowDerivative (fullFullArrow K n hn s t g) x).symm w))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

theorem fullChart_source_iff (s : Circle) (x : Source) :
    x ∈ (fullChart s).source ↔ x.1 ∈ (longitudeChart s).source := by
  simp [fullChart]

theorem fullFull_self_mem (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (g : ZMod n) {x : E3} (hx : x ∈ fullChartDomain K s) :
    x ∈ (fullFullArrow K n hn s s g).domain := by
  refine ⟨⟨hx.1, mem_univ _, ?_⟩, hx⟩
  apply (fullChart_source_iff s _).mpr
  exact (fullChart_source_iff s _).mp ((fullChart s).map_target hx.1)

theorem fullFull_self_apply (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (g : ZMod n) {x : E3} (hx : x ∈ fullChartDomain K s) :
    (fullFullArrow K n hn s s g).toFun x = fullDeck n hn g x := by
  apply splitModel.injective
  change splitModel (fullChart s (sourceRotation (deckRoot n hn g) ((fullChart s).symm x))) = _
  simp only [fullChart_apply, ContinuousLinearEquiv.apply_symm_apply, sourceRotation_apply,
    fullChart_symm_apply, split_fullDeck]
  exact Prod.ext ((longitudeChart s).right_inv ((mem_fullChart_target s x).mp hx.1)) rfl

theorem fullFull_self_derivative (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (g : ZMod n) {x : E3} (hx : x ∈ fullChartDomain K s) :
    arrowDerivative (fullFullArrow K n hn s s g) x = fullDeck n hn g := by
  have hxa := fullFull_self_mem K n hn s g hx
  have heq : (fullFullArrow K n hn s s g).toFun =ᶠ[𝓝 x] fullDeck n hn g :=
    Filter.eventuallyEq_of_mem ((fullChartDomain_open K s).mem_nhds hx)
      (fun _ hy => fullFull_self_apply K n hn s g hy)
  have hmap : (arrowDerivative (fullFullArrow K n hn s s g) x).toContinuousLinearMap =
      (fullDeck n hn g).toContinuousLinearMap := by
    rw [arrowDerivative_eq _ x hxa,
      fderivWithin_of_isOpen (fullFullArrow K n hn s s g).domain_open hxa, heq.fderiv_eq]
    exact (fullDeck n hn g).hasFDerivAt.fderiv
  apply ContinuousLinearEquiv.ext
  funext v
  exact congrArg (fun L : E3 →L[ℝ] E3 => L v) hmap

theorem deck_scalar {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (hn : n ≠ 0) (s : Circle) (g : ZMod n) {x : E3} (hx : x ∈ fullChartDomain K s) :
    fullScalar u s (fullDeck n hn g x) =
      gaugeLinear (deckGauge ell (deckRoot n hn g)) (fullScalar u s x) := by
  have h := fullFull_scalar u hn s s g (fullFull_self_mem K n hn s g hx)
  rwa [fullFull_self_apply K n hn s g hx] at h

theorem deck_covector {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (hn : n ≠ 0) (s : Circle) (g : ZMod n) {x : E3} (hx : x ∈ fullChartDomain K s) :
    fullCovector u s (fullDeck n hn g x) =
      (gaugeIsometry (deckGauge ell (deckRoot n hn g))).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fullCovector u s x).comp (fullDeck n hn g).symm.toContinuousLinearMap) := by
  have h := fullFull_covector u hn s s g (fullFull_self_mem K n hn s g hx)
  rwa [fullFull_self_apply K n hn s g hx, fullFull_self_derivative K n hn s g hx] at h

theorem fullCovector_add {K : Representative} {n ell : ℕ} (u v : Core K n ell)
    (s : Circle) (x : E3) : fullCovector (u+v) s x = fullCovector u s x + fullCovector v s x := by
  apply ContinuousLinearMap.ext
  intro w
  change fullCovectorCLM K ((fullChart s).symm x)
      (cover u ((fullChart s).symm x) + cover v ((fullChart s).symm x)) _ =
    fullCovectorCLM K ((fullChart s).symm x) (cover u ((fullChart s).symm x)) _ +
      fullCovectorCLM K ((fullChart s).symm x) (cover v ((fullChart s).symm x)) _
  simp only [fullCovectorCLM_apply, BoundaryFullCore.fullCovector, coefficientCovector_add]

theorem fullCovector_smul {K : Representative} {n ell : ℕ} (r : ℝ) (u : Core K n ell)
    (s : Circle) (x : E3) : fullCovector (r • u) s x = r • fullCovector u s x := by
  apply ContinuousLinearMap.ext
  intro w
  change fullCovectorCLM K ((fullChart s).symm x) (r • cover u ((fullChart s).symm x)) _ =
    r • fullCovectorCLM K ((fullChart s).symm x) (cover u ((fullChart s).symm x)) _
  simp only [fullCovectorCLM_apply, BoundaryFullCore.fullCovector, coefficientCovector_smul]

theorem fullCoefficients_add {K : Representative} {n ell : ℕ} (u v : Core K n ell)
    (s : Circle) (x : E3) :
    fullCoefficients (u+v) s x = fullCoefficients u s x + fullCoefficients v s x :=
  Prod.ext rfl (fullCovector_add u v s x)

theorem fullCoefficients_smul {K : Representative} {n ell : ℕ} (r : ℝ) (u : Core K n ell)
    (s : Circle) (x : E3) : fullCoefficients (r • u) s x = r • fullCoefficients u s x :=
  Prod.ext rfl (fullCovector_smul r u s x)

theorem fullFamily_add {K : Representative} {n ell : ℕ} (u v : Core K n ell)
    (s : Circle) (x : E3) : fullFamily (u+v) s x = fullFamily u s x + fullFamily v s x := by
  by_cases hx : x ∈ fullChartDomain K s
  · rw [fullFamily_eq _ _ hx, fullFamily_eq _ _ hx, fullFamily_eq _ _ hx,
      fullCoefficients_add]
  · rw [fullFamily_zeroOutside _ _ hx, fullFamily_zeroOutside _ _ hx,
      fullFamily_zeroOutside _ _ hx, zero_add]

theorem fullFamily_smul {K : Representative} {n ell : ℕ} (r : ℝ) (u : Core K n ell)
    (s : Circle) (x : E3) : fullFamily (r • u) s x = r • fullFamily u s x := by
  by_cases hx : x ∈ fullChartDomain K s
  · rw [fullFamily_eq _ _ hx, fullFamily_eq _ _ hx, fullCoefficients_smul]
  · rw [fullFamily_zeroOutside _ _ hx, fullFamily_zeroOutside _ _ hx]
    exact (smul_zero (M := ℝ) (A := Fiber) r).symm

end KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Full
