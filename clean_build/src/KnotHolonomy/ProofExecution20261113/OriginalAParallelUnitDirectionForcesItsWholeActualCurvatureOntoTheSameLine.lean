import KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings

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
open KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis
open private originalFiberSmooth smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_pair_for_slot from KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings

namespace KnotHolonomy.ProofExecution20261113.OriginalAParallelUnitDirectionForcesItsWholeActualCurvatureOntoTheSameLine

universe u

/-- Commute a parallel action past the two ordered second derivatives,
using parallelism on the first derivative section itself. -/
private theorem parallel_native
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (A : ASDConfiguration.SmoothSU2Connection E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ n : ASDAdjoint.CovariantTensor E 0,
    let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
      ASDAdjoint.AdjointFiber.toEnd _ (n p 0) (s p)
    (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
      ASDAdjoint.SmoothOriginalSection E (R s) ∧
      ∀ (q : P) (d : Tan q),
        A.val.val (R s) q d =
          ASDAdjoint.AdjointFiber.toEnd _ (n q 0) (A.val.val s q d)) →
    ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ASDAdjoint.SmoothOriginalSection E s → ∀ q : P,
        ASDClosedGraph.nativeCurvatureAction E A.val.val X Y (R s) q =
          ASDAdjoint.AdjointFiber.toEnd _ (n q 0)
            (ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q) := by
  intro P Tan n R hpar X Y s hX hY hs q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  let VF := ASDConfiguration.VectorField (G := G)
  let H (D : VF) : ASDAdjoint.OriginalSection E :=
    fun p => A.val.val s p (D p)
  have hH (D : VF) (hD : ASDConfiguration.SmoothVectorField D) :
      ASDAdjoint.SmoothOriginalSection E (H D) := by
    have h := A.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
    intro p
    exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hD p)
  have first (D : VF) :
      (fun p => A.val.val (R s) p (D p)) = R (H D) := by
    funext p
    exact (hpar s hs).2 p (D p)
  have second (D Q : VF) (hD : ASDConfiguration.SmoothVectorField D) :
      A.val.val (fun p => A.val.val (R s) p (D p)) q (Q q) =
        ASDAdjoint.AdjointFiber.toEnd _ (n q 0)
          (A.val.val (fun p => A.val.val s p (D p)) q (Q q)) := by
    rw [first D]
    exact (hpar (H D) (hH D hD)).2 q (Q q)
  have bracket := (hpar s hs).2 q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
  unfold ASDClosedGraph.nativeCurvatureAction
  rw [second Y X hY, second X Y hX, bracket, map_sub, map_sub]

theorem a_parallel_unit_direction_forces_its_whole_actual_curvature_onto_the_same_line :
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
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDAdjoint.CovariantTensor E 0) (F : Two),
      par n A → (∀ q, ‖n q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      nonscalar n ∧ ∀ (q : P) (v : Fin 2 → Tan q),
        F q v = ⟪n q 0, F q v⟫_ℝ • n q 0 := by
  intro K disk ν omega S W P E Tan Two par nonscalar A n F hpar hn hF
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
  have axis (q : P) :=
    every_commuting_adjoint_in_the_actual_rank_two_fiber_is_a_real_multiple_of_its_unit_axis
      S q (n q 0) (hn q)
  refine ⟨fun q => ⟨(axis q).1, (axis q).2.1⟩, ?_⟩
  intro q v
  obtain ⟨X, Y, hX, hY, hv⟩ := smooth_pair_for_slot W q v
  rw [← hv]
  apply (axis q).2.2
  intro a
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q a
  let R := fun (t : ASDAdjoint.OriginalSection E) (p : P) =>
    ASDAdjoint.AdjointFiber.toEnd _ (n p 0) (t p)
  have hRs : ASDAdjoint.SmoothOriginalSection E (R s) := (hpar s hs).1
  have h := parallel_native E A n hpar X Y s hX hY hs q
  change ASDClosedGraph.nativeCurvatureAction E A.val.val X Y (R s) q =
    ASDAdjoint.AdjointFiber.toEnd _ (n q 0)
      (ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q) at h
  rw [hF X Y (R s) hX hY hRs q, hF X Y s hX hY hs q] at h
  have hRq : R s q = ASDAdjoint.AdjointFiber.toEnd _ (n q 0) a := by
    dsimp only [R]
    rw [hsq]
  rw [hRq, hsq] at h
  exact h.symm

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
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDAdjoint.CovariantTensor E 0) (F : Two),
      par n A → (∀ q, ‖n q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      nonscalar n ∧ ∀ (q : P) (v : Fin 2 → Tan q),
        F q v = ⟪n q 0, F q v⟫_ℝ • n q 0 := a_parallel_unit_direction_forces_its_whole_actual_curvature_onto_the_same_line.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAParallelUnitDirectionForcesItsWholeActualCurvatureOntoTheSameLine
