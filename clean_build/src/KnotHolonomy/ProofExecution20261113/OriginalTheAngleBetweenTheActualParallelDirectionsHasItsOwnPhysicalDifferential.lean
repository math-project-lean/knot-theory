import KnotHolonomy.ProofExecution20261113.OriginalTwoGenuineSmoothConnectionsGiveTheThreeActualCommutatorActions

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
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalTwoGenuineSmoothConnectionsGiveTheThreeActualCommutatorActions

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAngleBetweenTheActualParallelDirectionsHasItsOwnPhysicalDifferential

universe u

theorem the_angle_between_the_actual_parallel_directions_has_its_own_physical_differential :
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
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two) (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E B.val.val a →
      CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad n →
      CovariantSobolev.SmoothTensor ad j → par n A → par j B →
      (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
      let aX := fun (X : ASDConfiguration.VectorField (G := W)) (p : P) => a p ![X p]
      let isC := fun (q : P) (x y z : ASDAdjoint.Fiber E q) =>
        ∀ u : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ z u =
          ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y u) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x u)
      let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
      let b := fun X (q : P) => ⟪n q 0 + j q 0, aX X q⟫_ℝ
      ∃ D : ASDAdjoint.NativeAdjointConnection E S.adjoint B.val.val,
      nonscalar n ∧ nonscalar j ∧
      (∀ (q : P) (v : Fin 2 → Tan q),
        F q v = ⟪n q 0, F q v⟫_ℝ • n q 0 ∧ Z q v = ⟪j q 0, Z q v⟫_ℝ • j q 0) ∧
      (∀ (q : P) (v : Tan q), D.val (fun p => j p 0) q v = 0 ∧
        isC q (n q 0) (a q ![v]) (D.val (fun p => n p 0) q v)) ∧
      (∀ X, ASDConfiguration.SmoothVectorField X →
        ASDAdjoint.SmoothSection E S.adjoint (aX X)) ∧
      (∀ X Y, ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P,
        let Δ := D.val (aX Y) q (X q) - D.val (aX X) q (Y q) -
          a q ![_root_.VectorField.mlieBracket (𝓡 4) X Y q]
        isC q (aX X q) (aX Y q) (F q ![X q, Y q] - Z q ![X q, Y q] - Δ)) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ c ∧
      (∀ (q : P) (v : Tan q), mvfderiv (𝓡 4) c q v =
        ⟪D.val (fun p => n p 0) q v, j q 0⟫_ℝ) ∧
      ∀ X, ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (b X) ∧
        ∀ (q : P) (v : Tan q), mvfderiv (𝓡 4) (b X) q v =
          ⟪D.val (fun p => n p 0) q v, aX X q⟫_ℝ +
          ⟪n q 0 + j q 0, D.val (aX X) q v⟫_ℝ := by
  intro K disk ν omega S W P E Tan Two par nonscalar ad A B n j F Z a hAB ha hn hj
    hnA hjB hunit hF hZ aX isC c b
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
  obtain ⟨D⟩ := NativeAdjointConnectionConstruction.inducedConnectionGoal E S.adjoint B
  obtain ⟨hns, hjs, hlines, hpar, hT, hcurv⟩ :=
    two_genuine_smooth_connections_give_the_three_actual_commutator_actions
      S A B n j F Z a hAB ha hn hj hnA hjB hunit hF hZ D
  let L : ASDAdjoint.Section E := fun p => n p 0
  let R : ASDAdjoint.Section E := fun p => j p 0
  have hL : ASDAdjoint.SmoothSection E S.adjoint L :=
    original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint n hn
  have hR : ASDAdjoint.SmoothSection E S.adjoint R :=
    original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint j hj
  obtain ⟨hc, hdc⟩ :=
    same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
      S B D L R hL hR
  have hr (q : P) (v : Tan q) : D.val R q v = 0 := (hpar q v).1
  refine ⟨D, hns, hjs, hlines, hpar, hT, hcurv, hc, ?_, ?_⟩
  · intro q v
    have h := hdc q v
    rw [hr q v, inner_zero_right, add_zero] at h
    exact h
  · intro X hX
    have hsum : ASDAdjoint.SmoothSection E S.adjoint (L + R) := by
      intro p
      exact (hL p).add_section (hR p)
    obtain ⟨hb, hdb⟩ :=
      same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
        S B D (L + R) (aX X) hsum (hT X hX)
    refine ⟨hb, ?_⟩
    intro q v
    have he : D.val (L + R) q v = D.val L q v := by
      rw [D.val.isCovariantDerivativeOnUniv.add
        ((hL q).mdifferentiableAt (by simp))
        ((hR q).mdifferentiableAt (by simp)) (mem_univ q),
        add_apply, hr q v, add_zero]
    have h := hdb q v
    rw [he] at h
    exact h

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
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two) (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E B.val.val a →
      CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad n →
      CovariantSobolev.SmoothTensor ad j → par n A → par j B →
      (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
      let aX := fun (X : ASDConfiguration.VectorField (G := W)) (p : P) => a p ![X p]
      let isC := fun (q : P) (x y z : ASDAdjoint.Fiber E q) =>
        ∀ u : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ z u =
          ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y u) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x u)
      let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
      let b := fun X (q : P) => ⟪n q 0 + j q 0, aX X q⟫_ℝ
      ∃ D : ASDAdjoint.NativeAdjointConnection E S.adjoint B.val.val,
      nonscalar n ∧ nonscalar j ∧
      (∀ (q : P) (v : Fin 2 → Tan q),
        F q v = ⟪n q 0, F q v⟫_ℝ • n q 0 ∧ Z q v = ⟪j q 0, Z q v⟫_ℝ • j q 0) ∧
      (∀ (q : P) (v : Tan q), D.val (fun p => j p 0) q v = 0 ∧
        isC q (n q 0) (a q ![v]) (D.val (fun p => n p 0) q v)) ∧
      (∀ X, ASDConfiguration.SmoothVectorField X →
        ASDAdjoint.SmoothSection E S.adjoint (aX X)) ∧
      (∀ X Y, ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P,
        let Δ := D.val (aX Y) q (X q) - D.val (aX X) q (Y q) -
          a q ![_root_.VectorField.mlieBracket (𝓡 4) X Y q]
        isC q (aX X q) (aX Y q) (F q ![X q, Y q] - Z q ![X q, Y q] - Δ)) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ c ∧
      (∀ (q : P) (v : Tan q), mvfderiv (𝓡 4) c q v =
        ⟪D.val (fun p => n p 0) q v, j q 0⟫_ℝ) ∧
      ∀ X, ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (b X) ∧
        ∀ (q : P) (v : Tan q), mvfderiv (𝓡 4) (b X) q v =
          ⟪D.val (fun p => n p 0) q v, aX X q⟫_ℝ +
          ⟪n q 0 + j q 0, D.val (aX X) q v⟫_ℝ := the_angle_between_the_actual_parallel_directions_has_its_own_physical_differential.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheAngleBetweenTheActualParallelDirectionsHasItsOwnPhysicalDifferential
