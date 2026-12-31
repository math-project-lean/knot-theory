import KnotHolonomy.ProofExecution20261113.OriginalTheSameScalarAngularFormGivesTheExteriorDifferenceWithoutChoosingAnyNewChart
import KnotHolonomy.ProofExecution20261113.OriginalTheAngleBetweenTheActualParallelDirectionsHasItsOwnPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalOneChartSmoothScalarCorrectionGivesItsActualSmoothAdjointTensor

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalTheSameScalarAngularFormGivesTheExteriorDifferenceWithoutChoosingAnyNewChart
open KnotHolonomy.ProofExecution20261113.OriginalTheAngleBetweenTheActualParallelDirectionsHasItsOwnPhysicalDifferential
open private smooth_from_scalar_evaluation from KnotHolonomy.ProofExecution20261113.OriginalOneChartSmoothScalarCorrectionGivesItsActualSmoothAdjointTensor
open private globalize_section_germ from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private smooth_pair_for_slot from KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneActualAngularFormSuppliesEveryWeightedScalarTestOnTheTwoAxes

universe u

private theorem smooth_scalar_on_open
    {K : Representative} {disk : ImmersedDisk K} (W : Completion.Geometry disk) :
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) →
      ∀ U : Set P, IsOpen U →
      ∀ Y : ASDConfiguration.VectorField (G := W),
        ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) P)) U →
        ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => l x (Y x)) U := by
  intro P Tan l hl U hU Y hY q hq
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  obtain ⟨X, hX, he⟩ := globalize_section_germ (F := Model 4) (E := Tan) U hU Y hY q hq
  apply ContMDiffAt.contMDiffWithinAt
  apply (hl X hX q).congr_of_eventuallyEq
  filter_upwards [he] with p hp
  exact congrArg (l p) hp.symm

theorem the_one_actual_angular_form_supplies_every_weighted_scalar_test_on_the_two_axes :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    let nonscalar := fun (r : ASDAdjoint.CovariantTensor E 0) =>
      ∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
        ¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r q 0) a = z • a
    let ad := ASDAdjoint.AdjointModel
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let good := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (r : ASDAdjoint.CovariantTensor E 0) (v : ASDAdjoint.CovariantTensor E 1) =>
      (∀ (q : P) (X : Tan q), v q ![X] = w q X • r q 0) ∧
      CovariantSobolev.SmoothTensor ad v ∧
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p)))
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two) (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E B.val.val a →
      CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad n →
      CovariantSobolev.SmoothTensor ad j → par n A → par j B →
      (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
    ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
    (∀ s, 0 ≤ s → h s = (1 + s)⁻¹) → (∀ s, |h s| ≤ 2) →
    nonscalar n ∧ nonscalar j ∧
    (∀ q (v : Fin 2 → Tan q), ∃ s : ℝ, F q v = s • n q 0) ∧
    (∀ (q : P) (v : Tan q), |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖a q ![v]‖) ∧
    (∀ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) →
      ∃ v₁ v₂, good l n v₁ ∧ good l j v₂) ∧
    ∃ (τ : ∀ p : P, Tan p →L[ℝ] ℝ) (vτ : ASDAdjoint.CovariantTensor E 1),
      good τ j vτ ∧
      (∀ (q : P) (v : Tan q),
        τ q v = h (c q) * ⟪n q 0 + j q 0, a q ![v]⟫_ℝ ∧
        |τ q v| ≤ 4 * ‖a q ![v]‖) ∧
      ∀ q : P, 0 < c q →
        ∀ X Y : ASDConfiguration.VectorField (G := W),
          ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
          G q ![X q,Y q] = Z q ![X q,Y q] + dw τ X Y q • j q 0 := by
  intro K disk ν omega S W P E Tan Two par nonscalar ad dw good
    A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ G c h hh hinv hbound
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  obtain ⟨D, hnNS, hjNS, hcurv, haxis, _, hdiff, hc, hdc, hb⟩ :=
    @the_angle_between_the_actual_parallel_directions_has_its_own_physical_differential
      K disk ν omega S A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ
  have liftScalar (l : ∀ p : P, Tan p →L[ℝ] ℝ)
      (hl : ∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p)))
      (r : ASDAdjoint.CovariantTensor E 0)
      (hr : CovariantSobolev.SmoothTensor ad r) :
      ∃ v, good l r v := by
    let L : ∀ q : P, Tan q →L[ℝ] ASDAdjoint.Fiber E q :=
      fun q => (l q).smulRight (r q 0)
    let v : ASDAdjoint.CovariantTensor E 1 :=
      fun q => ContinuousMultilinearMap.ofSubsingleton ℝ (Tan q)
        (ASDAdjoint.Fiber E q) (0 : Fin 1) (L q)
    have hval : ∀ q : P, ∀ y : Fin 1 → Tan q, v q y = l q (y 0) • r q 0 := by
      intro q y
      rfl
    refine ⟨v, fun q X => hval q ![X], ?_, hl⟩
    apply smooth_from_scalar_evaluation E S.adjoint r l v hr hval
    exact smooth_scalar_on_open W l hl
  refine ⟨hnNS, hjNS, ?_, ?_⟩
  · intro q v
    exact ⟨⟪n q 0, F q v⟫_ℝ, (hcurv q v).1⟩
  let aX := fun (X : ASDConfiguration.VectorField (G := W)) (p : P) => a p ![X p]
  let b := fun X (p : P) => ⟪n p 0 + j p 0, aX X p⟫_ℝ
  let k : P → ℝ := h ∘ c
  let L : ∀ q : P, Tan q →L[ℝ] ASDAdjoint.Fiber E q :=
    fun q => (a q).toContinuousLinearMap (fun _ => 0) 0
  let τ : ∀ q : P, Tan q →L[ℝ] ℝ :=
    fun q => k q • ((innerSL ℝ (n q 0 + j q 0)).comp (L q))
  have hL (q : P) (v : Tan q) : L q v = a q ![v] := by
    change a q (Function.update (fun _ => 0) (0 : Fin 1) v) = _
    congr 1
    funext i
    fin_cases i
    simp
  have hτ (q : P) (v : Tan q) :
      τ q v = h (c q) * ⟪n q 0 + j q 0, a q ![v]⟫_ℝ := by
    change h (c q) * ⟪n q 0 + j q 0, L q v⟫_ℝ = _
    rw [hL]
  have evalτ (X : ASDConfiguration.VectorField (G := W)) :
      (fun p => τ p (X p)) = (fun p => h (c p) * b X p) := by
    funext p
    exact hτ p (X p)
  have smoothτ : ∀ X : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => τ p (X p)) := by
    intro X hX
    rw [evalτ X]
    have hk : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ k := hh.contMDiff.comp hc
    exact hk.mul (hb X hX).1
  let dn := fun (q : P) (v : Tan q) => D.val (fun p => n p 0) q v
  let bracket := fun (X Y : ASDConfiguration.VectorField (G := W)) =>
    _root_.VectorField.mlieBracket (𝓡 4) X Y
  let delta := fun (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
    D.val (aX Y) q (X q) - D.val (aX X) q (Y q) - a q ![bracket X Y q]
  let b₃ := fun (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
    ⟪n q 0 + j q 0, a q ![bracket X Y q]⟫_ℝ
  have exterior (X Y : ASDConfiguration.VectorField (G := W))
      (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
      (q : P) :
      mvfderiv (𝓡 4) (b Y) q (X q) - mvfderiv (𝓡 4) (b X) q (Y q) - b₃ X Y q =
        ⟪dn q (X q), aX Y q⟫_ℝ - ⟪dn q (Y q), aX X q⟫_ℝ +
          ⟪n q 0 + j q 0, delta X Y q⟫_ℝ := by
    have hx : mvfderiv (𝓡 4) (b X) q (Y q) =
        ⟪dn q (Y q), aX X q⟫_ℝ + ⟪n q 0 + j q 0, D.val (aX X) q (Y q)⟫_ℝ :=
      (hb X hX).2 q (Y q)
    have hy : mvfderiv (𝓡 4) (b Y) q (X q) =
        ⟪dn q (X q), aX Y q⟫_ℝ + ⟪n q 0 + j q 0, D.val (aX Y) q (X q)⟫_ℝ :=
      (hb Y hY).2 q (X q)
    rw [hy, hx]
    dsimp only [delta, b₃]
    rw [inner_sub_right, inner_sub_right]
    ring
  have tests (X Y : ASDConfiguration.VectorField (G := W))
      (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
      (q : P) :
      |mvfderiv (𝓡 4) c q (X q)| ≤ 2 * ‖a q ![X q]‖ ∧
      |τ q (X q)| ≤ 4 * ‖a q ![X q]‖ ∧
      (0 < c q → G q ![X q,Y q] = Z q ![X q,Y q] + dw τ X Y q • j q 0) := by
    let t : Fin 2 → Tan q := ![X q,Y q]
    let α := ⟪j q 0, Z q t⟫_ℝ
    let β := ⟪n q 0, F q t⟫_ℝ
    have hZq : Z q t = α • j q 0 := (hcurv q t).2
    have hFq : F q t = β • n q 0 := (hcurv q t).1
    have hcomm := hdiff X Y hX hY q
    have hcmt : β • n q 0 - α • j q 0 - delta X Y q =
        F q t - Z q t - delta X Y q := by
      rw [← hFq, ← hZq]
    obtain ⟨hd, ht, hout⟩ :=
      @the_same_scalar_angular_form_gives_the_exterior_difference_without_choosing_any_new_chart
        K disk ν omega S q (j q 0) (n q 0) (aX X q) (aX Y q)
        (dn q (X q)) (dn q (Y q)) (delta X Y q) α β
        (hunit q).2 (hunit q).1 (haxis q (X q)).2 (haxis q (Y q)).2
        (by rw [hcmt]; exact hcomm)
        c (b X) (b Y) (X q) (Y q) (b₃ X Y q) h
        hc (hb X hX).1 (hb Y hY).1 hh hinv hbound rfl rfl rfl
        (hdc q (X q)) (hdc q (Y q)) (exterior X Y hX hY q)
    refine ⟨hd, ?_, ?_⟩
    · rw [hτ]
      exact ht
    intro hpos
    have hdw : dw τ X Y q = β - α := by
      change mvfderiv (𝓡 4) (fun p => τ p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => τ p (X p)) q (Y q) - τ q (bracket X Y q) = _
      rw [evalτ Y, evalτ X, hτ]
      exact hout hpos
    change β • j q 0 = Z q t + dw τ X Y q • j q 0
    rw [hdw, hZq, ← add_smul, add_comm α (β - α), sub_add_cancel]
  have bounds (q : P) (v : Tan q) :
      |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖a q ![v]‖ ∧ |τ q v| ≤ 4 * ‖a q ![v]‖ := by
    obtain ⟨X, Y, hX, hY, he⟩ := smooth_pair_for_slot W q ![v,v]
    have hx : X q = v := congrFun he 0
    obtain ⟨hd, ht, _⟩ := tests X Y hX hY q
    rw [← hx]
    exact ⟨hd, ht⟩
  refine ⟨fun q v => (bounds q v).1, ?_, ?_⟩
  · intro l hl
    obtain ⟨v₁, hv₁⟩ := liftScalar l hl n hn
    obtain ⟨v₂, hv₂⟩ := liftScalar l hl j hj
    exact ⟨v₁, v₂, hv₁, hv₂⟩
  obtain ⟨vτ, hvτ⟩ := liftScalar τ smoothτ j hj
  refine ⟨τ, vτ, hvτ, fun q v => ⟨hτ q v, (bounds q v).2⟩, ?_⟩
  intro q hpos X Y hX hY
  exact (tests X Y hX hY q).2.2 hpos

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Two := ASDClosedGraph.TwoForm E
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    let nonscalar := fun (r : ASDAdjoint.CovariantTensor E 0) =>
      ∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
        ¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r q 0) a = z • a
    let ad := ASDAdjoint.AdjointModel
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let good := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (r : ASDAdjoint.CovariantTensor E 0) (v : ASDAdjoint.CovariantTensor E 1) =>
      (∀ (q : P) (X : Tan q), v q ![X] = w q X • r q 0) ∧
      CovariantSobolev.SmoothTensor ad v ∧
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p)))
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two) (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E B.val.val a →
      CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad n →
      CovariantSobolev.SmoothTensor ad j → par n A → par j B →
      (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
    ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
    (∀ s, 0 ≤ s → h s = (1 + s)⁻¹) → (∀ s, |h s| ≤ 2) →
    nonscalar n ∧ nonscalar j ∧
    (∀ q (v : Fin 2 → Tan q), ∃ s : ℝ, F q v = s • n q 0) ∧
    (∀ (q : P) (v : Tan q), |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖a q ![v]‖) ∧
    (∀ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) →
      ∃ v₁ v₂, good l n v₁ ∧ good l j v₂) ∧
    ∃ (τ : ∀ p : P, Tan p →L[ℝ] ℝ) (vτ : ASDAdjoint.CovariantTensor E 1),
      good τ j vτ ∧
      (∀ (q : P) (v : Tan q),
        τ q v = h (c q) * ⟪n q 0 + j q 0, a q ![v]⟫_ℝ ∧
        |τ q v| ≤ 4 * ‖a q ![v]‖) ∧
      ∀ q : P, 0 < c q →
        ∀ X Y : ASDConfiguration.VectorField (G := W),
          ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
          G q ![X q,Y q] = Z q ![X q,Y q] + dw τ X Y q • j q 0 := the_one_actual_angular_form_supplies_every_weighted_scalar_test_on_the_two_axes.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneActualAngularFormSuppliesEveryWeightedScalarTestOnTheTwoAxes
