import KnotHolonomy.ProofExecution20261113.OriginalEndSphereLocalPrimitivesHaveTheirSameGlobalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalEndTubeScalarOneFormsHaveTheirActualLocalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalEndSpherePrimitiveOverlapsHaveTheirActualLocallyConstantDifferences

noncomputable section

open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff ContinuousMap
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SphereIntegration FlatCorrespondence
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive

def ExpectedWholeB2338 : Prop :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let E := ℝ × E2
  ∀ (K : Representative) (n : ℕ) (p₀ : S3)
    (a : ∀ p : S3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
    (radius : Circle → ℝ) (aTube : Circle → E → E →L[ℝ] ℝ),
    0 < n →
    let Reg : Set S3 := (range K)ᶜ
    let chart := fun p : S3 => extChartAt (𝓡 3) p
    let U := fun s : Circle =>
      Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) (radius s)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    (∀ p ∈ Reg,
      let e := chart p
      let coeff : E3 → E3 →L[ℝ] ℝ := fun x : E3 =>
        (a (e.symm x)).comp (mfderiv 𝓘(ℝ,E3) (𝓡 3) e.symm x)
      ∃ B : Set E3, IsOpen B ∧ Convex ℝ B ∧ e p ∈ B ∧ B ⊆ e.target ∧
        (∀ x ∈ B, e.symm x ∈ Reg) ∧ ContDiffOn ℝ ∞ coeff B ∧
        ∀ x ∈ B, ∀ v w : E3, fderiv ℝ coeff x v w = fderiv ℝ coeff x w v) →
    (∀ s,
      0 < radius s ∧ radius s ≤ tubeRadius K ∧
      ContDiffOn ℝ ∞ (aTube s) (U s) ∧
      (∀ x ∈ U s, ∀ v w : E, fderiv ℝ (aTube s) x v w = fderiv ℝ (aTube s) x w v) ∧
      (∀ c x, x ∈ U s → ∀ v : E, aTube s (R c x) (R c v) = aTube s x v) ∧
      (∀ x ∈ U s, x.2 ≠ 0 → ∀ v : E,
        aTube s x v = a (Φ s x) (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) →
    ∃! g : C(S3, ℝ), g p₀ = 0 ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ g Reg ∧
      (∀ p ∈ Reg, mfderiv (𝓡 3) 𝓘(ℝ,ℝ) g p = a p) ∧
      (∀ s,
        ContDiffOn ℝ ∞ (fun x => g (Φ s x)) (U s) ∧
        (∀ x ∈ U s, g (Φ s x) = segmentPrimitive (aTube s) (0 : E) x + g (K s)) ∧
        ∀ x ∈ U s, HasFDerivAt (fun w => g (Φ s w)) (aTube s x) x)


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Unknotting.DiagramEquivalence

private abbrev EndCoordinates := EuclideanSpace ℝ (Fin 3)

private theorem right_inverse_derivative_surjective {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {i : X → S3} {j : S3 → X} {x : X} (hPoint : j (i x) = x)
    (hi : MDifferentiableAt 𝓘(ℝ,X) (𝓡 3) i x)
    (hj : MDifferentiableAt (𝓡 3) 𝓘(ℝ,X) j (i x))
    (hRight : i ∘ j =ᶠ[𝓝 (i x)] id) :
    Surjective (mfderiv 𝓘(ℝ,X) (𝓡 3) i x) := by
  have hi' : MDifferentiableAt 𝓘(ℝ,X) (𝓡 3) i (j (i x)) := by rwa [hPoint]
  intro w
  let z := mfderiv (𝓡 3) 𝓘(ℝ,X) j (i x) w
  have hChain := mfderiv_comp_apply (i x) hi' hj w
  have heq := hRight.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_id] at heq
  have hEval := congrArg (fun (L : TangentSpace (𝓡 3) (i x) →L[ℝ] EndCoordinates) => L w) heq
  change mfderiv (𝓡 3) (𝓡 3) (i ∘ j) (i x) w = w at hEval
  change mfderiv (𝓡 3) (𝓡 3) (i ∘ j) (i x) w =
    mfderiv 𝓘(ℝ,X) (𝓡 3) i (j (i x)) z at hChain
  rw [hPoint] at hChain
  exact ⟨z, hChain.symm.trans hEval⟩

private theorem regular_chart_patch
    (K : Representative) (a : ∀ q : S3, TangentSpace (𝓡 3) q →L[ℝ] ℝ) (p : S3) :
    let e := extChartAt (𝓡 3) p
    let coeff : EndCoordinates → EndCoordinates →L[ℝ] ℝ := fun x : EndCoordinates =>
      (a (e.symm x)).comp (mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 3) e.symm x)
    ∀ {B : Set EndCoordinates}, IsOpen B → Convex ℝ B → e p ∈ B → B ⊆ e.target →
      (∀ x ∈ B, e.symm x ∈ (range K)ᶜ) → ContDiffOn ℝ ∞ coeff B →
      (∀ x ∈ B, ∀ v w : EndCoordinates, fderiv ℝ coeff x v w = fderiv ℝ coeff x w v) →
      ∃ (V : Set S3) (f : S3 → ℝ), IsOpen V ∧ p ∈ V ∧ V ⊆ (range K)ᶜ ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ f V ∧ ∀ q ∈ V, mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q = a q := by
  intro e coeff B hB hConv hp hBT hBReg hCoeff hClosed
  let F := segmentPrimitive coeff (e p)
  let f := F ∘ e
  let V := e.symm '' B
  have hVeq : V = e.source ∩ e ⁻¹' B := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.map_target (hBT hx), by
        change e (e.symm x) ∈ B
        rwa [e.right_inv (hBT hx)]⟩
    · rintro ⟨hq, hBq⟩
      exact ⟨e q, hBq, e.left_inv hq⟩
  have hV : IsOpen V := by
    rw [hVeq]
    exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hB
  have hF : ContDiffOn ℝ ∞ F B :=
    segmentPrimitive_contDiffOn hConv hB coeff hCoeff hClosed hp
  have hFD (x : EndCoordinates) (hx : x ∈ B) : HasFDerivAt F (coeff x) x :=
    segmentPrimitive_hasFDerivAt hConv hB coeff (hCoeff.differentiableOn (by simp)) hClosed hp hx
  have hChartAt (q : S3) (hq : q ∈ e.source) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ,EndCoordinates) ∞ e q := by
    apply contMDiffAt_extChartAt'
    change q ∈ (extChartAt (𝓡 3) p).source at hq
    simpa only [extChartAt_source] using hq
  have hSm : ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ f V := by
    intro q hq
    rw [hVeq] at hq
    have hFq := ((hF (e q) hq.2).contDiffAt (hB.mem_nhds hq.2)).contMDiffAt
    exact (hFq.comp q (hChartAt q hq.1)).contMDiffWithinAt
  refine ⟨V, f, hV, ⟨e p, hp, e.left_inv (mem_extChartAt_source p)⟩, ?_, hSm, ?_⟩
  · rintro q ⟨x, hx, rfl⟩
    exact hBReg x hx
  · rintro q ⟨x, hx, rfl⟩
    have hxt := hBT hx
    have hxs := e.map_target hxt
    have hIS : ContMDiffAt 𝓘(ℝ,EndCoordinates) (𝓡 3) ∞ e.symm x :=
      (contMDiffOn_extChartAt_symm p x hxt).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hxt)
    have hI := hIS.mdifferentiableAt (by simp)
    have hJ := (hChartAt (e.symm x) hxs).mdifferentiableAt (by simp)
    have hRight : (e.symm ∘ e) =ᶠ[𝓝 (e.symm x)] id :=
      Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source p).mem_nhds hxs)
        (fun _ hq => e.left_inv hq)
    have hSurj := right_inverse_derivative_surjective (e.right_inv hxt) hI hJ hRight
    have hFmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) f (e.symm x) :=
      ((hSm (e.symm x) ⟨x, hx, rfl⟩).contMDiffAt
        (hV.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
    have hPull : (f ∘ e.symm) =ᶠ[𝓝 x] F := by
      filter_upwards [hB.mem_nhds hx] with y hy
      change F (e (e.symm y)) = F y
      rw [e.right_inv (hBT hy)]
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hSurj w
    have hChain := mfderiv_comp_apply x hFmd hI v
    rw [mfderiv_eq_fderiv, hPull.fderiv_eq, (hFD x hx).fderiv] at hChain
    exact hChain.symm

private theorem actual_tube_image_regular (K : Representative) (n : ℕ) (s : Circle) {r : ℝ}
    (hr : r ≤ tubeRadius K) :
    let U : Set (ℝ × E2) := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
    let Φ := fun x : ℝ × E2 => tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    Φ '' {x ∈ U | x.2 ≠ 0} = (Φ '' U) ∩ (range K)ᶜ := by
  intro U Φ
  have hImage (x : ℝ × E2) (hx : x ∈ U) : Φ x ∈ range K ↔ x.2 = 0 := by
    let y : ClosedTubeSource K := ⟨tubeSourceCover n (tubeLongitudeCover s x), by
      change ‖NormalCone.coverMap n x.2‖ ≤ tubeRadius K
      rw [NormalCone.coverMap_norm]
      exact (mem_ball_zero_iff.mp hx.2).le.trans hr⟩
    change closedTubeMap K y ∈ range K ↔ x.2 = 0
    rw [closedTubeMap_mem_knotImage_iff]
    change NormalCone.coverMap n x.2 = 0 ↔ x.2 = 0
    constructor
    · intro h
      exact by_contra (fun hne => NormalCone.coverMap_ne_zero n hne h)
    · intro h
      simp [h, NormalCone.coverMap]
  ext q
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun h => h0 ((hImage x hx).mp h)⟩
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h => hn ((hImage x hx).mpr h)⟩, rfl⟩

private theorem tube_origin (K : Representative) (n : ℕ) (s : Circle) :
    tubeMap K (tubeSourceCover n (tubeLongitudeCover s (0 : ℝ × E2))) = K s := by
  change tubeMap K (DiagramReparametrization.angularCurve s 0, NormalCone.coverMap n 0) = K s
  have h0 : NormalCone.coverMap n 0 = 0 := by simp [NormalCone.coverMap]
  rw [DiagramReparametrization.angularCurve_zero, h0, tubeMap_zero]

private theorem ambient_shift_derivative {f g : S3 → ℝ} {q : S3} {c : ℝ}
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f q)
    (h : g =ᶠ[𝓝 q] fun y => f y + c) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ g q ∧
      mfderiv (𝓡 3) 𝓘(ℝ,ℝ) g q = mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q := by
  have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun _ : S3 => c) q := contMDiffAt_const
  refine ⟨(hf.add hc).congr_of_eventuallyEq h, ?_⟩
  have hG := h.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))
  change mfderiv (𝓡 3) 𝓘(ℝ,ℝ) g q =
    mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (f + fun _ : S3 => c) q at hG
  rw [hG, mfderiv_add (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    mfderiv_const, add_zero]

open private actual_tube_local_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalEndTubeScalarOneFormsHaveTheirActualLocalPrimitive

/-- The actual normalized global primitive of the same closed end-sphere scalar form. -/
theorem the_same_original_end_closed_scalar_one_form_has_its_actual_global_primitive : ExpectedWholeB2338 := by

  classical
  intro K n p₀ a radius aTube hn Reg chart U Φ R hRegular hTube
  let E := ℝ × E2
  have hReg : IsOpen Reg := KnotHolonomy.Family.KnotComplement.complement_isOpen K
  have hU (s : Circle) : IsOpen (U s) := isOpen_Ioo.prod Metric.isOpen_ball
  have hU0 (s : Circle) : (0 : E) ∈ U s :=
    ⟨⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩, Metric.mem_ball_self (hTube s).1⟩
  have hUConv (s : Circle) : Convex ℝ (U s) := (convex_Ioo _ _).prod (convex_ball _ _)
  have hRegExists (p : Reg) :
      ∃ (V : Set S3) (f : S3 → ℝ), IsOpen V ∧ p.val ∈ V ∧ V ⊆ Reg ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ f V ∧
        ∀ q ∈ V, mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q = a q := by
    obtain ⟨B, hB, hConv, hp, hBT, hRegB, hS, hClosed⟩ := hRegular p.val p.property
    exact regular_chart_patch K a p.val hB hConv hp hBT hRegB hS hClosed
  choose regDom regF hRegPatch using hRegExists
  let F := fun s : Circle => segmentPrimitive (aTube s) (0 : E)
  have hAxisExists (s : Circle) :
      ∃ f : S3 → ℝ,
        IsOpen (Φ s '' U s) ∧ ContinuousOn f (Φ s '' U s) ∧
        (∀ q ∈ Φ s '' U s, q ∈ Reg → ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f q ∧
          mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q = a q) ∧
        F s 0 = 0 ∧ ContDiffOn ℝ ∞ (F s) (U s) ∧
        (∀ x ∈ U s, HasFDerivAt (F s) (aTube s x) x) ∧
        ∀ x ∈ U s, f (Φ s x) = F s x := by
    obtain ⟨hr, hRadius, hS, hC, hR, hPull⟩ := hTube s
    obtain ⟨hV, hVR, _, _, hPrim⟩ := KnotHolonomy.ProofExecution20261113.OriginalEndTubeScalarOneFormsHaveTheirActualLocalPrimitive.the_same_original_end_tube_scalar_one_forms_have_their_actual_local_primitive K n s (radius s) hn hr hRadius
    obtain ⟨hF0, hFS, hFD, _, f, hCont, hSmooth, _, hValue, hDer, _⟩ :=
      hPrim (aTube s) hS hC hR
    refine ⟨f, hV, hCont, ?_, hF0, hFS, hFD, hValue⟩
    intro q hq hqr
    have heq := actual_tube_image_regular K n s hRadius
    have hq' : q ∈ Φ s '' {x ∈ U s | x.2 ≠ 0} := by
      change Φ s '' {x ∈ U s | x.2 ≠ 0} = (Φ s '' U s) ∩ Reg at heq
      rw [heq]
      exact ⟨hq, hqr⟩
    obtain ⟨x, ⟨hx, hxOff⟩, rfl⟩ := hq'
    have hqVR : Φ s x ∈ Φ s '' {x ∈ U s | x.2 ≠ 0} := ⟨x, ⟨hx, hxOff⟩, rfl⟩
    have hSmoothAt : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ f (Φ s x) :=
      (hSmooth (Φ s x) hqVR).contMDiffAt (hVR.mem_nhds hqVR)
    have hxTube : tubeSourceCover n (tubeLongitudeCover s x) ∈ (tubeDomainOpen K : Set Source) := by
      change ‖NormalCone.coverMap n x.2‖ < tubeRadius K
      rw [NormalCone.coverMap_norm]
      exact (mem_ball_zero_iff.mp hx.2).trans_le hRadius
    obtain ⟨ψ, hψS, hψx, hRight⟩ := actual_tube_local_inverse (K := K) (s := s) hn.ne' hxOff hxTube
    have hPhiS : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ (Φ s) x :=
      (tubeMap_contMDiff K).contMDiffAt.comp x
        ((tubeSourceCover_contMDiffAt n hxOff).comp x (tubeLongitudeCover_contMDiff s).contMDiffAt)
    have hSurj := right_inverse_derivative_surjective hψx
      (hPhiS.mdifferentiableAt (by simp)) (hψS.mdifferentiableAt (by simp)) hRight
    refine ⟨hSmoothAt, ContinuousLinearMap.ext ?_⟩
    intro w
    obtain ⟨v, rfl⟩ := hSurj w
    let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) v
    have hD := hDer x ⟨hx, hxOff⟩ v₀
    have hP := hPull x hx hxOff v₀
    change mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f (Φ s x)
      (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v₀)) = aTube s x v₀ at hD
    rw [ContinuousLinearEquiv.symm_apply_apply] at hD hP
    exact hD.trans hP
  choose axis hAxis using hAxisExists
  let I := Sum Reg Circle
  let D : I → Set S3 := Sum.elim regDom (fun s => Φ s '' U s)
  let f : I → S3 → ℝ := Sum.elim regF axis
  have hPatch (i : I) : IsOpen (D i) ∧ ContinuousOn (f i) (D i) ∧
      (∀ q ∈ D i, q ∈ Reg → ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (f i) q ∧
        mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (f i) q = a q) := by
    cases i with
    | inl p =>
      obtain ⟨hOpen, _, _, hDiff, hDer⟩ := hRegPatch p
      exact ⟨hOpen, hDiff.continuousOn, fun q hq _ =>
        ⟨(hDiff q hq).contMDiffAt (hOpen.mem_nhds hq), hDer q hq⟩⟩
    | inr s =>
      obtain ⟨hOpen, hCont, hDiff, _⟩ := hAxis s
      exact ⟨hOpen, hCont, hDiff⟩
  have hCover (q : S3) : ∃ i : I, q ∈ D i := by
    by_cases hq : q ∈ Reg
    · exact ⟨Sum.inl ⟨q,hq⟩, (hRegPatch ⟨q,hq⟩).2.1⟩
    · change ¬ q ∉ range K at hq
      obtain ⟨s, rfl⟩ := not_not.mp hq
      exact ⟨Sum.inr s, ⟨0, hU0 s, tube_origin K n s⟩⟩
  have hOverlap (i j : I) (q : S3) (hq : q ∈ D i ∩ D j) :
      ∃ W : Set S3, IsOpen W ∧ q ∈ W ∧ W ⊆ D i ∩ D j ∧
        ∀ y ∈ W, f i y - f j y = f i q - f j q := by
    obtain ⟨W, hW, hqW, hSub, _, _, hConst⟩ :=
      KnotHolonomy.ProofExecution20261113.OriginalEndSpherePrimitiveOverlapsHaveTheirActualLocallyConstantDifferences.the_same_end_sphere_primitive_overlaps_have_locally_constant_differences K q (D i ∩ D j) ((hPatch i).1.inter (hPatch j).1) hq
    refine ⟨W, hW, hqW, hSub, hConst (f i) (f j)
      ((hPatch i).2.1.mono inter_subset_left) ((hPatch j).2.1.mono inter_subset_right) ?_⟩
    intro y hy
    have hi := (hPatch i).2.2 y hy.1.1 hy.2
    have hj := (hPatch j).2.2 y hy.1.2 hy.2
    exact ⟨hi.1.mdifferentiableAt (by simp), hj.1.mdifferentiableAt (by simp), hi.2.trans hj.2.symm⟩
  have hGlobal := KnotHolonomy.ProofExecution20261113.OriginalEndSphereLocalPrimitivesHaveTheirSameGlobalPrimitive.the_same_original_end_sphere_local_primitives_have_their_same_global_primitive I D f p₀ (fun i => (hPatch i).1) hCover
    (fun i => (hPatch i).2.1) hOverlap
  obtain ⟨g, ⟨hg0, hRep⟩, hUnique⟩ := hGlobal
  have hgAt (q : S3) (hq : q ∈ Reg) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ g q ∧ mfderiv (𝓡 3) 𝓘(ℝ,ℝ) g q = a q := by
    obtain ⟨i, hqi⟩ := hCover q
    obtain ⟨W, hW, hqW, _, hC⟩ := hRep i q hqi
    have hGerm : (g : S3 → ℝ) =ᶠ[𝓝 q] fun y => f i y + (g q - f i q) := by
      filter_upwards [hW.mem_nhds hqW] with y hy
      linarith [hC y hy]
    obtain ⟨hSm, hDer⟩ := (hPatch i).2.2 q hqi hq
    obtain ⟨hGS, hGD⟩ := ambient_shift_derivative hSm hGerm
    exact ⟨hGS, hGD.trans hDer⟩
  have hFullTube (s : Circle) :
      ContDiffOn ℝ ∞ (fun x => g (Φ s x)) (U s) ∧
        (∀ x ∈ U s, g (Φ s x) = F s x + g (K s)) ∧
        ∀ x ∈ U s, HasFDerivAt (fun w => g (Φ s w)) (aTube s x) x := by
    obtain ⟨_, _, _, hF0, hFS, hFD, hVal⟩ := hAxis s
    let d : U s → ℝ := fun x => g (Φ s x.val) - F s x.val
    have hPhi : Continuous (fun x : U s => Φ s x.val) := by
      have hCont : Continuous (Φ s) :=
        (tubeMap_contMDiff K).continuous.comp
          ((continuous_id.prodMap (CompatibleCover.coverMap_continuous n)).comp
              (tubeLongitudeCover_contMDiff s).continuous)
      exact hCont.comp continuous_subtype_val
    have hd : IsLocallyConstant d := by
      apply (IsLocallyConstant.iff_exists_open d).mpr
      intro x
      obtain ⟨W, hW, hxW, _, hC⟩ := hRep (Sum.inr s) (Φ s x.val) ⟨x.val, x.property, rfl⟩
      refine ⟨(fun y : U s => Φ s y.val) ⁻¹' W, hW.preimage hPhi, hxW, ?_⟩
      intro y hy
      have hc := hC (Φ s y.val) hy
      change g (Φ s y.val) - axis s (Φ s y.val) =
        g (Φ s x.val) - axis s (Φ s x.val) at hc
      rw [hVal y.val y.property, hVal x.val x.property] at hc
      exact hc
    let : PreconnectedSpace (U s) :=
      isPreconnected_iff_preconnectedSpace.mp (hUConv s).isPreconnected
    have hAll (x : E) (hx : x ∈ U s) : g (Φ s x) = F s x + g (K s) := by
      have heq := hd.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨0, hU0 s⟩
      change g (Φ s x) - F s x = g (Φ s 0) - F s 0 at heq
      rw [hF0, show Φ s 0 = K s from tube_origin K n s, sub_zero] at heq
      linarith
    refine ⟨(hFS.add contDiffOn_const).congr hAll, hAll, ?_⟩
    intro x hx
    have hEq : (fun w => g (Φ s w)) =ᶠ[𝓝 x] fun w => F s w + g (K s) :=
      Filter.eventuallyEq_of_mem ((hU s).mem_nhds hx) hAll
    exact ((hFD x hx).add_const (g (K s))).congr_of_eventuallyEq hEq
  refine ⟨g, ⟨hg0, fun q hq => (hgAt q hq).1.contMDiffWithinAt,
    fun q hq => (hgAt q hq).2, hFullTube⟩, ?_⟩
  rintro g' ⟨hg'0, hGS, hGD, _⟩
  apply hUnique g'
  refine ⟨hg'0, ?_⟩
  intro i q hqi
  obtain ⟨W, hW, hqW, hSub, _, _, hConst⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalEndSpherePrimitiveOverlapsHaveTheirActualLocallyConstantDifferences.the_same_end_sphere_primitive_overlaps_have_locally_constant_differences K q (D i) (hPatch i).1 hqi
  refine ⟨W, hW, hqW, hSub, hConst g' (f i) g'.continuous.continuousOn (hPatch i).2.1 ?_⟩
  intro y hy
  obtain ⟨hSm, hDer⟩ := (hPatch i).2.2 y hy.1 hy.2
  exact ⟨((hGS y hy.2).contMDiffAt (hReg.mem_nhds hy.2)).mdifferentiableAt (by simp),
    hSm.mdifferentiableAt (by simp), (hGD y hy.2).trans hDer.symm⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive
