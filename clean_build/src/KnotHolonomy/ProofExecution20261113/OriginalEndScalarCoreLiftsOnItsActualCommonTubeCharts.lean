import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualSpatialRows
import KnotHolonomy.ProofExecution20261113.OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness
import KnotHolonomy.ProofExecution20261113.OriginalEndTubeScalarOneFormsHaveTheirActualLocalPrimitive

noncomputable section

open Set Filter Function Topology Manifold Bundle
open scoped Manifold ContDiff BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreLiftsOnItsActualCommonTubeCharts

def ExpectedWholeB2362 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let U := fun r : ℝ => Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let Lift := fun (s : Circle) (r : ℝ) (a : F) (α : E → E →L[ℝ] ℝ) =>
      ContDiffOn ℝ ∞ α (U r) ∧
        (∀ c x, x ∈ U r → ∀ v : E, α (R c x) (R c v) = α x v) ∧
        ∀ x ∈ U r, x.2 ≠ 0 →
          ∃ hx : Φ s x ∉ range K, ∀ v : E,
            let q : P := ⟨Φ s x,hx⟩
            α x v = a q
              ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    (∀ (s : Circle) (r : ℝ) (a b : F) (α β : E → E →L[ℝ] ℝ) (c : ℝ),
      Lift s r a α → Lift s r b β →
      Lift s r (a+b) (α+β) ∧ Lift s r (c • a) (c • α)) ∧
    ∀ a : F, CovariantSobolev.SmoothTensor ℝ (T a) →
      (∀ s : Circle, ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧ ∃ α, Lift s r a α) →
      ∀ (s : Circle) (r : ℝ), 0 < r → r ≤ tubeRadius K →
        ∃ α, Lift s r a α ∧ ∀ β, Lift s r a β → EqOn α β (U r)

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

open private actual_tube_image_regular from
  KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive
open private ambient_coeff actual_restricted_chart_coeff_germ same_tube_off_axis_dense from
  KnotHolonomy.ProofExecution20261113.OriginalEndVanishingCurlSuppliesItsActualRegularAndAxisClosedness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private abbrev Coordinates := ℝ × E2

private def ambientForm (K : Representative)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (p : S3) : TangentSpace (𝓡 3) p →L[ℝ] ℝ := by
  classical
  exact if hp : p ∉ range K then
    let q : Complement K := ⟨p, hp⟩
    (a q).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q).inverse
  else 0

private theorem ambientForm_at (K : Representative)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (q : Complement K) :
    ambientForm K a q.val =
      (a q).comp (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q).inverse := by
  have hq : q.val ∉ range K := q.property
  simp only [ambientForm, dite_eq_left hq]

private theorem ambientForm_restrict (K : Representative)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (q : Complement K) :
    (ambientForm K a q.val).comp
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q) = a q := by
  rw [ambientForm_at]
  let inclusion : Model 3 →L[ℝ] Model 3 :=
    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q
  let form : Model 3 →L[ℝ] ℝ := a q
  change (form.comp inclusion.inverse).comp inclusion = form
  have hInclusion : inclusion = ContinuousLinearMap.id ℝ (Model 3) :=
    OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_boundary_inclusion_derivative_is_identity K q
  simp only [hInclusion, ContinuousLinearMap.inverse_id, ContinuousLinearMap.comp_id]

private theorem actual_ambient_coeff_smooth (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (hT : CovariantSobolev.SmoothTensor ℝ (fun q : Complement K =>
      ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q))) :
    ∀ p ∈ (range K)ᶜ, ContDiffAt ℝ ∞ (ambient_coeff (ambientForm K a) p)
      (extChartAt (𝓡 3) p p) := by
  intro p hp
  let q : Complement K := ⟨p, hp⟩
  let c := extChartAt (𝓡 3) q
  let native : Model 3 → Model 3 →L[ℝ] ℝ := fun z =>
    (a (c.symm z)).comp (mfderiv 𝓘(ℝ,Model 3) (𝓡 3) c.symm z)
  have hActual :=
    OriginalEndScalarOneFormCurlIsItsActualChartDerivative.the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative
      K n hn a hT q
  have hNative : ContDiffAt ℝ ∞ native (c q) :=
    (hActual.1 (c q) (mem_extChartAt_target q)).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
  have hGerm : ambient_coeff (ambientForm K a) p =ᶠ[𝓝 (c q)] native := by
    refine (actual_restricted_chart_coeff_germ K (ambientForm K a) q).trans ?_
    filter_upwards with z
    exact congrArg (fun A : Model 3 →L[ℝ] ℝ =>
      A.comp (mfderiv 𝓘(ℝ,Model 3) (𝓡 3) c.symm z))
      (ambientForm_restrict K a (c.symm z))
  change ContDiffAt ℝ ∞ (ambient_coeff (ambientForm K a) p) (c q)
  exact hNative.congr_of_eventuallyEq hGerm

/-- The actual physical differential pulled back through a smooth manifold map. -/
private theorem actual_ambient_pullback_smooth
    (a : ∀ p : S3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
    (f : Coordinates → S3) (U : Set Coordinates) (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ,Coordinates) (𝓡 3) ∞ f U) (x : Coordinates) (hx : x ∈ U)
    (hCoeff : ContDiffAt ℝ ∞ (ambient_coeff a (f x)) (extChartAt (𝓡 3) (f x) (f x))) :
    ContDiffAt ℝ ∞ (fun y : Coordinates =>
      ((a (f y)).comp (mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) f y) : Coordinates →L[ℝ] ℝ)) x := by
  let p := f x
  let c := extChartAt (𝓡 3) p
  let ψ : Coordinates → Model 3 := fun y => c (f y)
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hFx := (hF x hx).contMDiffAt (hU.mem_nhds hx)
  have hChart (q : S3) (hq : q ∈ c.source) : ContMDiffAt (𝓡 3) 𝓘(ℝ,Model 3) ∞ c q :=
    contMDiffAt_extChartAt' (n := ∞) (by simpa only [c, extChartAt_source] using hq)
  have hψ : ContDiffAt ℝ ∞ ψ x := ((hChart p hp).comp x hFx).contDiffAt
  have hCoeffAt : ContDiffAt ℝ ∞ (ambient_coeff a p) (ψ x) := hCoeff
  have hAlong : ContDiffAt ℝ ∞ (fun y => ambient_coeff a p (ψ y)) x := hCoeffAt.comp x hψ
  have hDerivative : ContDiffAt ℝ ∞ (fderiv ℝ ψ) x := hψ.fderiv_right (by simp)
  have hLocal : ContDiffAt ℝ ∞ (fun y => (ambient_coeff a p (ψ y)).comp (fderiv ℝ ψ y)) x :=
    hAlong.clm_comp hDerivative
  have hSource : ∀ᶠ y in 𝓝 x, f y ∈ c.source :=
    hFx.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)
  apply hLocal.congr_of_eventuallyEq
  filter_upwards [hSource, hU.mem_nhds hx] with y hy hyU
  have hFy := (hF y hyU).contMDiffAt (hU.mem_nhds hyU)
  have hIn : MDifferentiableAt 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model 3) ψ y :=
    ((hChart (f y) hy).comp y hFy).mdifferentiableAt (by simp)
  have hψy : ψ y ∈ c.target := c.map_source hy
  have hOut : MDifferentiableAt 𝓘(ℝ,Model 3) (𝓡 3) c.symm (ψ y) :=
    (((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) p) _ hψy).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hψy)).mdifferentiableAt (by simp)
  have hBack : (c.symm ∘ ψ) =ᶠ[𝓝 y] f := Filter.eventuallyEq_of_mem
    (hFy.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hy))
    (fun z hz => c.left_inv hz)
  have hd := hBack.mfderiv_eq (I := 𝓘(ℝ,Coordinates)) (I' := 𝓡 3)
  change mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) (c.symm ∘ ψ) y =
    mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) f y at hd
  have hChain := hd.symm.trans (mfderiv_comp y hOut hIn)
  rw [mfderiv_eq_fderiv] at hChain
  change (a (f y)).comp (mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) f y) =
    ((a (c.symm (ψ y))).comp (mfderiv 𝓘(ℝ,Model 3) (𝓡 3) c.symm (ψ y))).comp (fderiv ℝ ψ y)
  rw [hChain, c.left_inv hy]
  rfl

private theorem native_pull_eval (K : Representative)
    (a : ∀ q : Complement K, TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (f : Coordinates → S3) (x : Coordinates) (hx : f x ∉ range K) (v : Coordinates) :
    let q : Complement K := ⟨f x, hx⟩
    ((ambientForm K a (f x)).comp (mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) f x)) v =
      a q ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q).inverse
        (mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) f x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))) := by
  intro q
  exact DFunLike.congr_fun (ambientForm_at K a q)
    (mfderiv 𝓘(ℝ,Coordinates) (𝓡 3) f x v)

private theorem actual_tube_smooth_off_axis (K : Representative) (n : ℕ) (s : Circle)
    (x : Coordinates) (hx : x.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ,Coordinates) (𝓡 3) ∞
      (fun y => tubeMap K (tubeSourceCover n (tubeLongitudeCover s y))) x :=
  (tubeMap_contMDiff K).contMDiffAt.comp x
    ((tubeSourceCover_contMDiffAt n hx).comp x (tubeLongitudeCover_contMDiff s).contMDiffAt)

/-- Each actual physical tube lifts the same core on every allowed radius. -/
theorem the_same_original_end_scalar_core_lifts_on_its_actual_common_tube_charts :
    ExpectedWholeB2362 := by
  classical
  intro K n hn P E F T U Φ R Lift
  constructor
  · intro s r a b α β c hα hβ
    constructor
    · refine ⟨hα.1.add hβ.1, ?_, ?_⟩
      · intro d x hx v
        change α (R d x) (R d v) + β (R d x) (R d v) = α x v + β x v
        rw [hα.2.1 d x hx v, hβ.2.1 d x hx v]
      · intro x hx h0
        obtain ⟨hp, ha⟩ := hα.2.2 x hx h0
        obtain ⟨_, hb⟩ := hβ.2.2 x hx h0
        refine ⟨hp, ?_⟩
        intro v
        let q : P := ⟨Φ s x, hp⟩
        let w := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
          (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))
        change α x v + β x v = a q w + b q w
        exact congrArg₂ (· + ·) (ha v) (hb v)
    · have hc : ContDiffOn ℝ ∞ (fun _ : E => c) (U r) := contDiffOn_const
      refine ⟨hc.smul hα.1, ?_, ?_⟩
      · intro d x hx v
        change c • α (R d x) (R d v) = c • α x v
        rw [hα.2.1 d x hx v]
      · intro x hx h0
        obtain ⟨hp, ha⟩ := hα.2.2 x hx h0
        refine ⟨hp, ?_⟩
        intro v
        let q : P := ⟨Φ s x, hp⟩
        let w := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
          (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))
        change c • α x v = c • a q w
        exact congrArg (c • ·) (ha v)
  · intro a hT hSmall s r hr hRadius
    obtain ⟨ρ, hρ, _hρRadius, α₀, hα₀⟩ := hSmall s
    let off : Set E := {x | x.2 ≠ 0}
    have hOffOpen : IsOpen off := isClosed_singleton.isOpen_compl.preimage continuous_snd
    have hU (t : ℝ) : IsOpen (U t) := isOpen_Ioo.prod Metric.isOpen_ball
    have hAxisInSmall (x : E) (hx : x ∈ U r) (h0 : x.2 = 0) : x ∈ U ρ := by
      refine ⟨hx.1, ?_⟩
      rw [h0]
      exact Metric.mem_ball_self hρ
    have hRegular (x : E) (hx : x ∈ U r) (h0 : x.2 ≠ 0) : Φ s x ∉ range K := by
      have hImage : Φ s x ∈ Φ s '' {y ∈ U r | y.2 ≠ 0} := ⟨x, ⟨hx, h0⟩, rfl⟩
      have hSet : Φ s '' {y ∈ U r | y.2 ≠ 0} = (Φ s '' U r) ∩ (range K)ᶜ :=
        actual_tube_image_regular K n s hRadius
      rw [hSet] at hImage
      exact hImage.2
    let ambient := ambientForm K a
    let pulled : E → E →L[ℝ] ℝ := fun x =>
      (ambient (Φ s x)).comp (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x)
    let α : E → E →L[ℝ] ℝ := fun x => if x.2 = 0 then α₀ x else pulled x
    have hSmallEq : EqOn α α₀ (U ρ) := by
      intro x hx
      by_cases h0 : x.2 = 0
      · exact ite_eq_left h0
      · obtain ⟨hp, hRead⟩ := hα₀.2.2 x hx h0
        change (if x.2 = 0 then α₀ x else pulled x) = α₀ x
        rw [ite_eq_right h0]
        apply ContinuousLinearMap.ext
        intro v
        exact (native_pull_eval K a (Φ s) x hp v).trans (hRead v).symm
    have hΦOn : ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ (Φ s) off := fun x hx =>
      (actual_tube_smooth_off_axis K n s x hx).contMDiffWithinAt
    have hSmooth : ContDiffOn ℝ ∞ α (U r) := by
      intro x hx
      by_cases h0 : x.2 = 0
      · have hSmallX := hAxisInSmall x hx h0
        have hNear := Filter.eventuallyEq_of_mem ((hU ρ).mem_nhds hSmallX) hSmallEq
        exact (((hα₀.1 x hSmallX).contDiffAt ((hU ρ).mem_nhds hSmallX)).congr_of_eventuallyEq
          hNear).contDiffWithinAt
      · have hCoeff := actual_ambient_coeff_smooth K n
          (Nat.cast_ne_zero.mpr hn.ne') a hT (Φ s x) (hRegular x hx h0)
        have hPull := actual_ambient_pullback_smooth ambient (Φ s) off hOffOpen hΦOn x h0 hCoeff
        have hNear : α =ᶠ[𝓝 x] pulled := Filter.eventuallyEq_of_mem
          (hOffOpen.mem_nhds h0) (fun y hy => ite_eq_right hy)
        exact (hPull.congr_of_eventuallyEq hNear).contDiffWithinAt
    obtain ⟨_, _, _, hFiber, _⟩ :=
      OriginalEndTubeScalarOneFormsHaveTheirActualLocalPrimitive.the_same_original_end_tube_scalar_one_forms_have_their_actual_local_primitive
        K n s r hn hr hRadius
    have hEquiv (c : CompatibleCover.deckSubgroup n) (x : E) (hx : x ∈ U r) (v : E) :
        α (R c x) (R c v) = α x v := by
      let L : E →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).prodMap
        (CompatibleCover.normalRotation c.val).toContinuousLinearEquiv.toContinuousLinearMap
      have hLU (y : E) (hy : y ∈ U r) : L y ∈ U r := by
        refine ⟨hy.1, ?_⟩
        change CompatibleCover.normalRotation c.val y.2 ∈ Metric.ball (0 : E2) r
        rw [mem_ball_zero_iff, CompatibleCover.normalRotation_norm]
        exact mem_ball_zero_iff.mp hy.2
      have hPhi (y : E) (hy : y ∈ U r) : Φ s y = Φ s (L y) :=
        (hFiber y (L y) hy (hLU y hy)).mpr ⟨c, rfl⟩
      change α (L x) (L v) = α x v
      by_cases h0 : x.2 = 0
      · have hL0 : (L x).2 = 0 := by
          change CompatibleCover.normalRotation c.val x.2 = 0
          rw [h0, map_zero]
        rw [hSmallEq (hAxisInSmall (L x) (hLU x hx) hL0),
          hSmallEq (hAxisInSmall x hx h0)]
        exact hα₀.2.1 c x (hAxisInSmall x hx h0) v
      · have hL0 : (L x).2 ≠ 0 := CompatibleCover.normalRotation_ne_zero c.val h0
        have hGerm : (Φ s ∘ L) =ᶠ[𝓝 x] Φ s :=
          Filter.eventuallyEq_of_mem ((hU r).mem_nhds hx) (fun y hy => (hPhi y hy).symm)
        have hMap := (actual_tube_smooth_off_axis K n s (L x) hL0).mdifferentiableAt (by simp)
        have hLSmooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (L : E → E) x :=
          L.contDiff.contDiffAt.contMDiffAt
        let derivative (y : E) : E →L[ℝ] Model 3 := mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) y
        have hDL : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (L : E → E) x = L := by
          rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
          apply ContinuousLinearMap.ext
          intro w
          rfl
        have hChain := mfderiv_comp x hMap (hLSmooth.mdifferentiableAt (by simp))
        rw [hDL] at hChain
        have hD : derivative x = (derivative (L x)).comp L :=
          (hGerm.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓡 3)).symm.trans hChain
        change (if (L x).2 = 0 then α₀ (L x) else pulled (L x)) (L v) =
          (if x.2 = 0 then α₀ x else pulled x) v
        rw [ite_eq_right hL0, ite_eq_right h0]
        change ambient (Φ s (L x)) (derivative (L x) (L v)) =
          ambient (Φ s x) (derivative x v)
        rw [← hPhi x hx, hD]
        rfl
    have hLift : Lift s r a α := by
      refine ⟨hSmooth, hEquiv, ?_⟩
      intro x hx h0
      have hp := hRegular x hx h0
      refine ⟨hp, ?_⟩
      intro v
      change (if x.2 = 0 then α₀ x else pulled x) v = _
      rw [ite_eq_right h0]
      exact native_pull_eval K a (Φ s) x hp v
    refine ⟨α, hLift, ?_⟩
    intro β hβ
    have hEq : EqOn α β (U r ∩ off) := by
      intro x hx
      obtain ⟨_, hαx⟩ := hLift.2.2 x hx.1 hx.2
      obtain ⟨_, hβx⟩ := hβ.2.2 x hx.1 hx.2
      apply ContinuousLinearMap.ext
      intro v
      exact (hαx v).trans (hβx v).symm
    have hDense : U r ⊆ closure (U r ∩ off) :=
      fun x hx => (hU r).inter_closure ⟨hx, same_tube_off_axis_dense x⟩
    exact hEq.of_subset_closure hSmooth.continuousOn hβ.1.continuousOn inter_subset_left hDense

end KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreLiftsOnItsActualCommonTubeCharts
