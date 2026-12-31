import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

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
open private originalFiberSmooth smoothOriginalSection_surjective_at from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private correctedSmoothSU2 from KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
open private original_reference_has_its_curvature from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

namespace KnotHolonomy.ProofExecution20261113.OriginalAnySmoothConnectionAndItsParallelDirectionDifferentiateTheScalarPerturbation

universe u

/-- Antisymmetrizing two covariant product rules. The arguments A and B are
the two original second derivatives, C is the original bracket derivative.
The last two quadratic terms have the same operator, in the same order. -/
private theorem subtract_rows {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (s hx hy A B C : V) (x y xy yx b : ℝ) :
    (A + (y • T hx + xy • T s) + x • T (hy + y • T s)) -
      (B + (x • T hy + yx • T s) + y • T (hx + x • T s)) -
      (C + b • T s) - (A - B - C) =
    (xy - yx - b) • T s := by
  rw [map_add, map_add, map_smul, map_smul, smul_add, smul_add,
    smul_comm x y (T (T s)), sub_smul, sub_smul]
  abel

/-- At the level of native operators, only the action of the difference on
original sections is needed. Parallelism is used before taking the alternating
part, once on each ordered pair of smooth vector fields. -/
private theorem operator_difference
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (U U₁ : ASDConfiguration.SmoothSU2Connection E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ T : ∀ p : P, E.Fiber p →L[ℝ] E.Fiber p,
    let S₀ := fun (s : ASDAdjoint.OriginalSection E) (p : P) => T p (s p)
    ∀ w : ∀ p : P, Tan p →L[ℝ] ℝ,
    (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
      ASDAdjoint.SmoothOriginalSection E (S₀ s) ∧
      ∀ (q : P) (d : Tan q), U.val.val (S₀ s) q d = T q (U.val.val s q d)) →
    (∀ D : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField D →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (D p))) →
    (∀ (s : ASDAdjoint.OriginalSection E) (q : P) (d : Tan q),
      U₁.val.val s q d = U.val.val s q d + w q d • T q (s q)) →
    ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
    ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
    ASDAdjoint.SmoothOriginalSection E s → ∀ q : P,
      ASDClosedGraph.nativeCurvatureAction E U₁.val.val X Y s q -
        ASDClosedGraph.nativeCurvatureAction E U.val.val X Y s q =
      (mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
       mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
       w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • T q (s q) := by
  intro P Tan T S₀ w hpar hw hact X Y s hX hY hs q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  let VF := ASDConfiguration.VectorField (G := G)
  let H (D : VF) : ASDAdjoint.OriginalSection E :=
    fun p => U.val.val s p (D p)
  let f (D : VF) : P → ℝ := fun p => w p (D p)
  let W (D : VF) : ASDAdjoint.OriginalSection E :=
    fun p => f D p • S₀ s p
  obtain ⟨hS, hparallel⟩ := hpar s hs
  have hH (D : VF) (hD : ASDConfiguration.SmoothVectorField D) :
      ASDAdjoint.SmoothOriginalSection E (H D) := by
    have h := U.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
    intro p
    exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hD p)
  have hW (D : VF) (hD : ASDConfiguration.SmoothVectorField D) :
      ASDAdjoint.SmoothOriginalSection E (W D) := by
    intro p
    exact (hw D hD p).smul_section (hS p)
  have hProduct (D Q : VF) (hD : ASDConfiguration.SmoothVectorField D) :
      U.val.val (W D) q (Q q) =
        f D q • T q (H Q q) + mvfderiv (𝓡 4) (f D) q (Q q) • T q (s q) := by
    have hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (f D) := hw D hD
    have hder := U.val.val.isCovariantDerivativeOnUniv.leibniz
      ((hS q).mdifferentiableAt (by simp)) ((hf q).mdifferentiableAt (by simp))
    change U.val.val (W D) q =
      f D q • U.val.val (S₀ s) q + (mvfderiv (𝓡 4) (f D) q).smulRight (S₀ s q) at hder
    rw [hder, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    exact congrArg (fun z : E.Fiber q => f D q • z + mvfderiv (𝓡 4) (f D) q (Q q) • T q (s q))
      (hparallel q (Q q))
  -- The inner derivative is replaced as an entire section. Its value at q
  -- alone would be insufficient for the outer covariant derivative.
  have hOuter (D Q : VF) (hD : ASDConfiguration.SmoothVectorField D) :
      U₁.val.val (fun p => U₁.val.val s p (D p)) q (Q q) =
        U.val.val (H D) q (Q q) +
          (f D q • T q (H Q q) + mvfderiv (𝓡 4) (f D) q (Q q) • T q (s q)) +
          f Q q • T q (H D q + f D q • T q (s q)) := by
    have hIn : (fun p => U₁.val.val s p (D p)) = H D + W D :=
      funext fun p => hact s p (D p)
    rw [hIn, hact, U.val.val.isCovariantDerivativeOnUniv.add
      (((hH D hD) q).mdifferentiableAt (by simp))
      (((hW D hD) q).mdifferentiableAt (by simp)) (mem_univ q)]
    change U.val.val (H D) q (Q q) + U.val.val (W D) q (Q q) +
      f Q q • T q (H D q + f D q • T q (s q)) = _
    rw [hProduct D Q hD]
  let Z := _root_.VectorField.mlieBracket (𝓡 4) X Y q
  unfold ASDClosedGraph.nativeCurvatureAction
  rw [hOuter Y X hY, hOuter X Y hX, hact s q]
  exact subtract_rows (T q) (s q) (H X q) (H Y q)
    (U.val.val (H Y) q (X q)) (U.val.val (H X) q (Y q)) (U.val.val s q Z)
    (f X q) (f Y q) (mvfderiv (𝓡 4) (f Y) q (X q))
    (mvfderiv (𝓡 4) (f X) q (Y q)) (w q Z)

theorem any_smooth_connection_and_its_parallel_direction_differentiate_the_scalar_perturbation :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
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
    let _μ : Measure P := S.measure
    let E := S.bundle
    let _g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (j : ASDAdjoint.CovariantTensor E 0),
    let S₀ := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
      ASDAdjoint.AdjointFiber.toEnd _ (j p 0) (s p)
    let par := fun (A : ASDConfiguration.SmoothSU2Connection E) =>
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (S₀ s) ∧
        ∀ (q : P) (d : Tan q),
          A.val.val (S₀ s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (A.val.val s q d)
    par U →
    ∀ (w : ∀ p : P, Tan p →L[ℝ] ℝ) (v : ASDAdjoint.CovariantTensor E 1),
    (∀ (q : P) (X : Tan q), v q ![X] = w q X • j q 0) →
    CovariantSobolev.SmoothTensor ad v →
    (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
    ∀ F : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E U.val.val F →
    (∀ (q : P) (X : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (v q ![X]) s) =
      ASDAdjoint.AdjointFiber.toEnd _ (v q ![X]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) ∧
    ∃ (U₁ : ASDConfiguration.SmoothSU2Connection E) (F₁ : ASDClosedGraph.TwoForm E),
      U₁.val.val = ASDAdjoint.addToConnection E U.val.val v ∧
      par U₁ ∧ ASDClosedGraph.CurvatureRepresents E U₁.val.val F₁ ∧
      ∀ X Y : ASDConfiguration.VectorField (G := G),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, (F₁ - F) q ![X q,Y q] =
          (mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
           mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
           w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • j q 0 := by
  intro K disk ν omega S G P _μ E _g ad Tan U j S₀ par hpar w v hvw hv hw F hF
  let _ := G.ambientCharts
  let _ := G.ambientManifold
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
  let _ := originalFiberSmooth E
  let J := S.adjoint
  let R (q : P) := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  let T (q : P) : E.Fiber q →L[ℝ] E.Fiber q := R q (j q 0)

  -- Use the real restriction for both scalar actions. The original operator
  -- on the fibre is complex linear, but the adjoint tensor is real linear.
  have hslot (q : P) (d : Tan q) (s : E.Fiber q) :
      R q (v q ![d]) s = w q d • T q s := by
    rw [hvw, map_smul, _root_.smul_apply]
  have hcomm (q : P) (d : Tan q) (s : E.Fiber q) :
      T q (R q (v q ![d]) s) = R q (v q ![d]) (T q s) := by
    rw [hslot, hslot, map_smul]
  refine ⟨hcomm, ?_⟩

  -- Both constructions are at the given connection. No equation for U
  -- or for its corrected connection enters the curvature computation.
  obtain ⟨U₁, hU₁⟩ := correctedSmoothSU2 E J U v hv
  obtain ⟨F₁, hF₁⟩ := original_reference_has_its_curvature E U₁
  have hact (s : ASDAdjoint.OriginalSection E) (q : P) (d : Tan q) :
      U₁.val.val s q d = U.val.val s q d + w q d • T q (s q) := by
    have hd : (![d] : Fin 1 → Tan q) = fun _ => d := by
      funext i
      fin_cases i
      rfl
    rw [hU₁, ASDAdjoint.addToConnection_apply]
    have he := hslot q d (s q)
    rw [hd] at he
    exact congrArg (fun z : E.Fiber q => U.val.val s q d + z) he

  -- The same endomorphism is parallel after the perturbation.
  have hpar₁ : par U₁ := by
    intro s hs
    refine ⟨(hpar s hs).1, ?_⟩
    intro q d
    rw [hact, hact, (hpar s hs).2]
    change T q (U.val.val s q d) + w q d • T q (T q (s q)) =
      T q (U.val.val s q d + w q d • T q (s q))
    rw [map_add, map_smul]
  refine ⟨U₁, F₁, hU₁, hpar₁, hF₁, ?_⟩
  intro X Y hX hY q

  -- Apply the native identities to one and the same smooth section.
  let dw := mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
    mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
    w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
  have htest (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
      R q (F₁ q ![X q,Y q]) (s q) - R q (F q ![X q,Y q]) (s q) =
        dw • T q (s q) := by
    have hh := operator_difference E U U₁ T w hpar hw hact X Y s hX hY hs q
    rw [hF₁ X Y s hX hY hs q, hF X Y s hX hY hs q] at hh
    exact hh

  -- Every fibre vector occurs as the value of a smooth test section.
  -- This recovers the actual traceless skew-Hermitian endomorphism.
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q a
  have he := htest s hs
  rw [hsq] at he
  change R q (F₁ q ![X q,Y q] - F q ![X q,Y q]) a =
    R q (dw • j q 0) a
  rw [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply]
  exact he

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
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
    let _μ : Measure P := S.measure
    let E := S.bundle
    let _g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (j : ASDAdjoint.CovariantTensor E 0),
    let S₀ := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
      ASDAdjoint.AdjointFiber.toEnd _ (j p 0) (s p)
    let par := fun (A : ASDConfiguration.SmoothSU2Connection E) =>
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (S₀ s) ∧
        ∀ (q : P) (d : Tan q),
          A.val.val (S₀ s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (A.val.val s q d)
    par U →
    ∀ (w : ∀ p : P, Tan p →L[ℝ] ℝ) (v : ASDAdjoint.CovariantTensor E 1),
    (∀ (q : P) (X : Tan q), v q ![X] = w q X • j q 0) →
    CovariantSobolev.SmoothTensor ad v →
    (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
    ∀ F : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E U.val.val F →
    (∀ (q : P) (X : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (v q ![X]) s) =
      ASDAdjoint.AdjointFiber.toEnd _ (v q ![X]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) ∧
    ∃ (U₁ : ASDConfiguration.SmoothSU2Connection E) (F₁ : ASDClosedGraph.TwoForm E),
      U₁.val.val = ASDAdjoint.addToConnection E U.val.val v ∧
      par U₁ ∧ ASDClosedGraph.CurvatureRepresents E U₁.val.val F₁ ∧
      ∀ X Y : ASDConfiguration.VectorField (G := G),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, (F₁ - F) q ![X q,Y q] =
          (mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
           mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
           w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • j q 0 := any_smooth_connection_and_its_parallel_direction_differentiate_the_scalar_perturbation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnySmoothConnectionAndItsParallelDirectionDifferentiateTheScalarPerturbation
