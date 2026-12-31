import KnotHolonomy.ProofExecution20261113.OriginalAParallelUnitDirectionForcesItsWholeActualCurvatureOntoTheSameLine
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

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
open KnotHolonomy.ProofExecution20261113.OriginalAParallelUnitDirectionForcesItsWholeActualCurvatureOntoTheSameLine
open private originalFiberSmooth smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoGenuineSmoothConnectionsGiveTheThreeActualCommutatorActions

universe u

/-- Cancellation in the original fibre after applying Leibniz in each order.
The final linear term is the connection difference evaluated on the bracket. -/
private theorem alternate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x y : V →L[ℂ] V) (s hx hy xy yx z dx dy b : V) :
    (xy + (dx + y hx) + x (hy + y s) -
      (yx + (dy + x hy) + y (hx + x s)) - (z + b)) -
      (xy - yx - z) - (dx - dy - b) =
      x (y s) - y (x s) := by
  rw [map_add, map_add]
  abel

/-- A smooth connection evaluated on a smooth direction gives another
smooth original section. This applies to both connections separately. -/
private theorem smooth_applied
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (B : ASDConfiguration.SmoothSU2Connection E)
    (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
    (X : ASDConfiguration.VectorField (G := G)) (hX : ASDConfiguration.SmoothVectorField X) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDAdjoint.SmoothOriginalSection E (fun p => B.val.val s p (X p)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  have h := B.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
  intro p
  exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hX p)

/-- Evaluate the entire curvature difference on a test section. In particular
the smoothness required for additivity of the outer derivative follows from
the difference of the two smooth inner derivatives. -/
private theorem native_alternation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A B : ASDConfiguration.SmoothSU2Connection E)
    (D : ASDAdjoint.NativeAdjointConnection E J B.val.val) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let Tan := TangentSpace (𝓡 4) (M := P)
    let VF := ASDConfiguration.VectorField (G := G)
    ∀ a : ASDAdjoint.CovariantTensor E 1,
    let T := fun (X : VF) (p : P) => a p ![X p]
    (∀ X, ASDConfiguration.SmoothVectorField X → ASDAdjoint.SmoothSection E J (T X)) →
    (∀ (s : ASDAdjoint.OriginalSection E) (q : P) (v : Tan q),
      A.val.val s q v = B.val.val s q v + ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (s q)) →
    ∀ (X Y : VF) (s : ASDAdjoint.OriginalSection E),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ASDAdjoint.SmoothOriginalSection E s → ∀ q : P,
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let z := _root_.VectorField.mlieBracket (𝓡 4) X Y q
      ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q -
        ASDClosedGraph.nativeCurvatureAction E B.val.val X Y s q -
        (op (D.val (T Y) q (X q)) (s q) - op (D.val (T X) q (Y q)) (s q) -
          op (a q ![z]) (s q)) =
        op (T X q) (op (T Y q) (s q)) - op (T Y q) (op (T X q) (s q)) := by
  intro P Tan VF a T hT hact X Y s hX hY hs q op z
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := originalFiberSmooth E
  let H (V : VF) : ASDAdjoint.OriginalSection E := fun p => B.val.val s p (V p)
  let L (V : VF) : ASDAdjoint.OriginalSection E := fun p => A.val.val s p (V p)
  let R (V : VF) : ASDAdjoint.OriginalSection E :=
    fun p => ASDAdjoint.AdjointFiber.toEnd _ (T V p) (s p)
  have hL (V : VF) : L V = H V + R V := funext fun p => hact s p (V p)
  have hR (V : VF) (hV : ASDConfiguration.SmoothVectorField V) :
      ASDAdjoint.SmoothOriginalSection E (R V) := by
    have he : R V = L V - H V := by
      rw [hL, add_sub_cancel_left]
    rw [he]
    intro p
    exact ((smooth_applied E A s hs V hV) p).sub_section
      ((smooth_applied E B s hs V hV) p)
  have product (V U : VF) (hV : ASDConfiguration.SmoothVectorField V) :
      B.val.val (R V) q (U q) =
        op (D.val (T V) q (U q)) (s q) + op (T V q) (H U q) := by
    have h := D.property.2 (T V) s (hT V hV) hs q (U q)
    change op (D.val (T V) q (U q)) (s q) =
      B.val.val (R V) q (U q) - op (T V q) (H U q) at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have outer (V U : VF) (hV : ASDConfiguration.SmoothVectorField V) :
      A.val.val (fun p => A.val.val s p (V p)) q (U q) =
        B.val.val (H V) q (U q) +
          (op (D.val (T V) q (U q)) (s q) + op (T V q) (H U q)) +
          op (T U q) (H V q + op (T V q) (s q)) := by
    have hH : ASDAdjoint.SmoothOriginalSection E (H V) := smooth_applied E B s hs V hV
    change A.val.val (L V) q (U q) = _
    rw [hL V, hact, B.val.val.isCovariantDerivativeOnUniv.add
      ((hH q).mdifferentiableAt (by simp))
      (((hR V hV) q).mdifferentiableAt (by simp)) (mem_univ q)]
    change B.val.val (H V) q (U q) + B.val.val (R V) q (U q) +
      op (T U q) (H V q + op (T V q) (s q)) = _
    rw [product V U hV]
  unfold ASDClosedGraph.nativeCurvatureAction
  rw [outer Y X hY, outer X Y hX, hact s q]
  exact alternate (op (T X q)) (op (T Y q)) (s q) (H X q) (H Y q)
    (B.val.val (H Y) q (X q)) (B.val.val (H X) q (Y q)) (B.val.val s q z)
    (op (D.val (T Y) q (X q)) (s q)) (op (D.val (T X) q (Y q)) (s q))
    (op (a q ![z]) (s q))

theorem two_genuine_smooth_connections_give_the_three_actual_commutator_actions :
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
      ∀ D : ASDAdjoint.NativeAdjointConnection E S.adjoint B.val.val,
      let aX := fun (X : ASDConfiguration.VectorField (G := W)) (p : P) => a p ![X p]
      let isC := fun (q : P) (x y z : ASDAdjoint.Fiber E q) =>
        ∀ u : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ z u =
          ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y u) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x u)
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
        isC q (aX X q) (aX Y q) (F q ![X q, Y q] - Z q ![X q, Y q] - Δ)) := by
  intro K disk ν omega S W P E Tan Two par nonscalar ad A B n j F Z a hAB ha hn hj
    hnA hjB hunit hF hZ D aX isC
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
  obtain ⟨hns, hline⟩ :=
    a_parallel_unit_direction_forces_its_whole_actual_curvature_onto_the_same_line
      S A n F hnA (fun q => (hunit q).1) hF
  obtain ⟨hjs, hline'⟩ :=
    a_parallel_unit_direction_forces_its_whole_actual_curvature_onto_the_same_line
      S B j Z hjB (fun q => (hunit q).2) hZ
  have one (q : P) (v : Tan q) : (fun _ : Fin 1 => v) = ![v] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hact (s : ASDAdjoint.OriginalSection E) (q : P) (v : Tan q) :
      A.val.val s q v = B.val.val s q v +
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (s q) := by
    rw [hAB, ASDAdjoint.addToConnection_apply, one q v]
  have hT (X : ASDConfiguration.VectorField (G := W))
      (hX : ASDConfiguration.SmoothVectorField X) :
      ASDAdjoint.SmoothSection E S.adjoint (aX X) := by
    have he : aX X = fun p => a p (fun _ => X p) := by
      funext p
      exact congrArg (fun t => a p t) (one p (X p)).symm
    rw [he]
    exact contMDiffOn_univ.mp
      (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E S.adjoint a ha univ isOpen_univ
        (fun _ => X) (fun _ => hX.contMDiffOn))
  refine ⟨hns, hjs, fun q v => ⟨hline q v, hline' q v⟩, ?_, hT, ?_⟩
  · intro q v
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
    constructor
    · have hj' := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint j hj
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro u
      obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q u
      change op (D.val (fun p => j p 0) q v) u = 0
      rw [← hsq]
      have h := D.property.2 (fun p => j p 0) s hj' hs q v
      apply h.trans
      unfold ASDAdjoint.derivativeAction
      exact sub_eq_zero.mpr ((hjB s hs).2 q v)
    · intro u
      obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q u
      have hn' := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint n hn
      let R : ASDAdjoint.OriginalSection E :=
        fun p => ASDAdjoint.AdjointFiber.toEnd _ (n p 0) (s p)
      have h := D.property.2 (fun p => n p 0) s hn' hs q v
      change op (D.val (fun p => n p 0) q v) (s q) =
        B.val.val R q v - op (n q 0) (B.val.val s q v) at h
      have hp : A.val.val R q v = op (n q 0) (A.val.val s q v) := (hnA s hs).2 q v
      rw [hact R, hact s, map_add] at hp
      change B.val.val R q v + op (a q ![v]) (op (n q 0) (s q)) =
        op (n q 0) (B.val.val s q v) + op (n q 0) (op (a q ![v]) (s q)) at hp
      rw [← hsq]
      apply h.trans
      exact sub_eq_sub_iff_add_eq_add.mpr (hp.trans (add_comm _ _))
  · intro X Y hX hY q Δ u
    obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q u
    have h := native_alternation E S.adjoint A B D a hT hact X Y s hX hY hs q
    dsimp only at h
    rw [hF X Y s hX hY hs q, hZ X Y s hX hY hs q, hsq] at h
    let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change R (F q ![X q, Y q] - Z q ![X q, Y q] - Δ) u = _
    dsimp only [Δ]
    rw [map_sub, sub_apply, map_sub, sub_apply,
      map_sub, sub_apply, map_sub, sub_apply]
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
      ∀ D : ASDAdjoint.NativeAdjointConnection E S.adjoint B.val.val,
      let aX := fun (X : ASDConfiguration.VectorField (G := W)) (p : P) => a p ![X p]
      let isC := fun (q : P) (x y z : ASDAdjoint.Fiber E q) =>
        ∀ u : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ z u =
          ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y u) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x u)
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
        isC q (aX X q) (aX Y q) (F q ![X q, Y q] - Z q ![X q, Y q] - Δ)) := two_genuine_smooth_connections_give_the_three_actual_commutator_actions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoGenuineSmoothConnectionsGiveTheThreeActualCommutatorActions
