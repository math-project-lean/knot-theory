import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferencePreservesItsSameCartanGenerator

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open private splitSectionSmooth
  from KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
open private complex_smul_section_at originalFiberSmooth
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothInvariantLineGivesTheActualUnitParallelTensor

universe u

/-- Compute the ordinary complex trace by factoring through the actual image.
The second composite acts on the line itself. -/
private theorem traceOfLineProjection
    (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (p : V →L[ℂ] V)
    (hp : ∀ v, p (p v) = p v)
    (hr : Module.finrank ℂ (LinearMap.range p.toLinearMap) = 1) :
    LinearMap.trace ℂ V p.toLinearMap = 1 := by
  let L := LinearMap.range p.toLinearMap
  let f : V →ₗ[ℂ] L := p.toLinearMap.rangeRestrict
  let g : L →ₗ[ℂ] V := L.subtype
  have hLine : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change p v.val = v.val
    obtain ⟨x,hx⟩ := v.property
    change p x = v.val at hx
    rw [← hx, hp]
  change LinearMap.trace ℂ V (g.comp f) = 1
  rw [LinearMap.trace_comp_comm' f g, hLine, LinearMap.trace_id]
  change Module.finrank ℂ L = 1 at hr
  rw [hr, Nat.cast_one]

private theorem projectionAdjoint
    (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (p : V →L[ℂ] V)
    (h : ∀ v w, inner ℂ (p v) w = inner ℂ v (p w)) :
    p.adjoint = p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (h v w).symm

/-- A trace-free scalar vanishes in complex dimension two. -/
private theorem nonscalarOfTraceless
    (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (j : V →L[ℂ] V)
    (hd : Module.finrank ℂ V = 2)
    (ht : LinearMap.trace ℂ V j.toLinearMap = 0)
    (hne : j ≠ 0) :
    ¬ ∃ z : ℂ, ∀ a : V, j a = z • a := by
  rintro ⟨z,hz⟩
  have hLin : j.toLinearMap = z • (LinearMap.id : V →ₗ[ℂ] V) :=
    LinearMap.ext hz
  rw [hLin,map_smul,LinearMap.trace_id,hd] at ht
  have hzero : z = 0 := by
    rw [smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_right (by norm_num)
  apply hne
  apply ContinuousLinearMap.ext
  intro v
  calc
    j v = z • v := hz v
    _ = (0 : ℂ) • v := by rw [hzero]
    _ = 0 := zero_smul ℂ v
    _ = (0 : V →L[ℂ] V) v := rfl

/-- The complex scalar action is smooth in the original bundle charts,
even though the derivative on the base is taken over the reals. -/
private theorem smoothImaginaryMultiple
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (s : ASDAdjoint.OriginalSection E)
    (hs : ASDAdjoint.SmoothOriginalSection E s) :
    ASDAdjoint.SmoothOriginalSection E (fun p => Complex.I • s p) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q
  exact complex_smul_section_at E (fun _ => Complex.I) s q contMDiffAt_const (hs q)

/-- Transport the projection equation along the polynomial defining the
axis. Every differentiated section is smooth for this same connection. -/
private theorem parallelPolynomial
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ p : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q,
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => p q (s q))) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, A.val.val (fun x => p x (s x)) q v = p q (A.val.val s q v)) →
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        let r : ASDAdjoint.OriginalSection E :=
          fun q => Complex.I • ((2 : ℂ) • p q (s q) - s q)
        ASDAdjoint.SmoothOriginalSection E r ∧
          ∀ q v, A.val.val r q v =
            Complex.I • ((2 : ℂ) • p q (A.val.val s q v) - A.val.val s q v) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  intro p hSmooth hPreserve s hs r
  let ps : ASDAdjoint.OriginalSection E := fun x => p x (s x)
  let t : ASDAdjoint.OriginalSection E := (ps + ps) - s
  have hPs : ASDAdjoint.SmoothOriginalSection E ps := hSmooth s hs
  have ht : ASDAdjoint.SmoothOriginalSection E t := by
    unfold ASDAdjoint.SmoothOriginalSection at hPs hs ⊢
    exact (hPs.add_section hPs).sub_section hs
  have hr : r = fun x => Complex.I • t x := by
    funext x
    change Complex.I • ((2 : ℂ) • ps x - s x) =
      Complex.I • (ps x + ps x - s x)
    rw [two_smul]
  rw [hr]
  refine ⟨smoothImaginaryMultiple E t ht, ?_⟩
  intro q v
  have hConst : A.val.val (fun x => Complex.I • t x) q v =
      Complex.I • A.val.val t q v := by
    have h := A.property.1 (fun _ => Complex.I) t contMDiff_const ht q v
    rw [mvfderiv_const] at h
    simpa only [zero_apply, zero_smul, add_zero] using h
  have hAdd (f g : ASDAdjoint.OriginalSection E)
      (hf : ASDAdjoint.SmoothOriginalSection E f)
      (hg : ASDAdjoint.SmoothOriginalSection E g) :
      A.val.val (f + g) q v = A.val.val f q v + A.val.val g q v := by
    have h := A.val.val.isCovariantDerivativeOnUniv.add
      ((hf q).mdifferentiableAt (by simp)) ((hg q).mdifferentiableAt (by simp))
      (by simp : q ∈ univ)
    exact DFunLike.congr_fun h v
  have hPlus : t + s = ps + ps := sub_add_cancel _ _
  have htValue : A.val.val t q v =
      (2 : ℂ) • p q (A.val.val s q v) - A.val.val s q v := by
    apply eq_sub_of_add_eq
    rw [← hAdd t s ht hs, hPlus, hAdd ps ps hPs hPs, two_smul]
    have hPres : A.val.val ps q v = p q (A.val.val s q v) := hPreserve s hs q v
    rw [hPres]
  rw [hConst,htValue]

/-- Keep the reducing projection and the axis together so later users
can apply the parallelism and trace identities to that very projection. -/
theorem one_smooth_invariant_line_gives_the_actual_unit_parallel_tensor :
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
    let E := S.bundle
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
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
    ∀ A : ASDConfiguration.SmoothSU2Connection E, ASDConfiguration.IsReducible E A →
    ∃ n : ASDAdjoint.CovariantTensor E 0,
      CovariantSobolev.SmoothTensor ad n ∧ par n A ∧ nonscalar n ∧
      (∀ q : P, ‖n q 0‖ = 1 ∧ ∀ v : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (n q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (n q 0) v) = -v) ∧
      ∃ p : ∀ q : P, E.Fiber q →L[ℂ] E.Fiber q,
        (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (n q 0) v =
          Complex.I • ((2 : ℂ) • p q v - v)) ∧
        (∀ q, (p q).adjoint = p q ∧ (p q).comp (p q) = p q ∧
          LinearMap.trace ℂ (E.Fiber q) (p q).toLinearMap = 1) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model))
          ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
          (fun z : TotalSpace SU2Model E.Fiber =>
            (⟨z.proj,p z.proj z.snd⟩ : TotalSpace SU2Model E.Fiber)) ∧
        ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
          ∀ (q : P) (v : Tan q),
            A.val.val (fun x => p x (s x)) q v = p q (A.val.val s q v) := by
  classical
  intro K disk ν omega S G P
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
  intro E ad Tan par nonscalar A hA
  obtain ⟨p,hIdem,hHerm,hRank,hMap,hPar⟩ := hA
  have hDim (q : P) : Module.finrank ℂ (E.Fiber q) = 2 := by
    let H := S.endGeometry
    let _ := H.fiberBundle
    let F := ASDWeightedGauge.EndModel
    let W := ASDWeightedGauge.EndFiber E
    have hq := FiberBundle.mem_baseSet_trivializationAt F W q
    let e := H.unitaryFrame q q hq
    simpa [SU2Model] using e.toLinearEquiv.finrank_eq
  have hProj (q : P) : (p q).adjoint = p q ∧ (p q).comp (p q) = p q ∧
      LinearMap.trace ℂ (E.Fiber q) (p q).toLinearMap = 1 := by
    refine ⟨projectionAdjoint (E.Fiber q) (p q) (hHerm q), ?_,
      traceOfLineProjection (E.Fiber q) (p q) (hIdem q) (hRank q)⟩
    apply ContinuousLinearMap.ext
    intro v
    exact hIdem q v
  have hSmooth (s : ASDAdjoint.OriginalSection E)
      (hs : ASDAdjoint.SmoothOriginalSection E s) :
      ASDAdjoint.SmoothOriginalSection E (fun q => p q (s q)) := by
    unfold ASDAdjoint.SmoothOriginalSection at hs ⊢
    exact hMap.comp hs
  let j := fun q : P => Complex.I • ((2 : ℂ) • p q - ContinuousLinearMap.id ℂ (E.Fiber q))
  have hj (q : P) : (j q).adjoint = -(j q) ∧
      LinearMap.trace ℂ (E.Fiber q) (j q).toLinearMap = 0 ∧
      (j q).comp (j q) = -(ContinuousLinearMap.id ℂ (E.Fiber q)) ∧ j q ≠ 0 :=
    OriginalCorrectedReferencePreservesItsSameCartanGenerator.the_actual_cartan_generator_of_projection
      (E.Fiber q) (p q) (hProj q).1 (hProj q).2.1 (hDim q) (hProj q).2.2
  let Adj := ASDAdjoint.Fiber E
  let T : ASDAdjoint.Section E := fun q => ⟨j q, (hj q).1,(hj q).2.1⟩
  let J : ASDAdjoint.CovariantTensor E 0 := fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (T q)
  have hT : ASDAdjoint.SmoothSection E S.adjoint T :=
    splitSectionSmooth S p T hSmooth (fun q w => rfl)
  have hJ : CovariantSobolev.SmoothTensor ad J := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E S.adjoint J).mpr
    intro V _ Y _
    exact (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
      (fun q => (⟨q,T q⟩ : TotalSpace ad Adj)) from hT).contMDiffOn
  have hParallel : par J A :=
    parallelPolynomial E A p hSmooth hPar
  have hNon : nonscalar J := by
    intro q
    exact ⟨hDim q,nonscalarOfTraceless (E.Fiber q) (j q)
      (hDim q) (hj q).2.1 (hj q).2.2.2⟩
  have hSquare (q : P) (v : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v := by
    change j q (j q v) = -v
    exact DFunLike.congr_fun (hj q).2.2.1 v
  have hUnit (q : P) : ‖J q 0‖ = 1 := by
    change ‖T q‖ = 1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [ASDAdjoint.AdjointFiber.norm_sq_trace]
    have ha : (j q).adjoint.comp (j q) = ContinuousLinearMap.id ℂ (E.Fiber q) := by
      have h1 : (j q).adjoint = -(j q) := (hj q).1
      have h2 : (j q).comp (j q) = -(ContinuousLinearMap.id ℂ (E.Fiber q)) := (hj q).2.2.1
      rw [h1]
      ext x
      change -(j q (j q x)) = x
      have he : j q (j q x) = -x := DFunLike.congr_fun h2 x
      rw [he,neg_neg]
    change (1 / 2 : ℝ) * (LinearMap.trace ℂ (E.Fiber q)
      (((j q).adjoint.comp (j q)).toLinearMap)).re = _
    rw [ha]
    change (1 / 2 : ℝ) * (LinearMap.trace ℂ (E.Fiber q) LinearMap.id).re = _
    rw [LinearMap.trace_id,hDim q]
    norm_num
  refine ⟨J,hJ,hParallel,hNon,?_,p,?_,hProj,hMap,hPar⟩
  · intro q
    exact ⟨hUnit q,hSquare q⟩
  · intro q v
    rfl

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
    let E := S.bundle
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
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
    ∀ A : ASDConfiguration.SmoothSU2Connection E, ASDConfiguration.IsReducible E A →
    ∃ n : ASDAdjoint.CovariantTensor E 0,
      CovariantSobolev.SmoothTensor ad n ∧ par n A ∧ nonscalar n ∧
      (∀ q : P, ‖n q 0‖ = 1 ∧ ∀ v : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (n q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (n q 0) v) = -v) ∧
      ∃ p : ∀ q : P, E.Fiber q →L[ℂ] E.Fiber q,
        (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (n q 0) v =
          Complex.I • ((2 : ℂ) • p q v - v)) ∧
        (∀ q, (p q).adjoint = p q ∧ (p q).comp (p q) = p q ∧
          LinearMap.trace ℂ (E.Fiber q) (p q).toLinearMap = 1) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model))
          ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
          (fun z : TotalSpace SU2Model E.Fiber =>
            (⟨z.proj,p z.proj z.snd⟩ : TotalSpace SU2Model E.Fiber)) ∧
        ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
          ∀ (q : P) (v : Tan q),
            A.val.val (fun x => p x (s x)) q v = p q (A.val.val s q v) := one_smooth_invariant_line_gives_the_actual_unit_parallel_tensor.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothInvariantLineGivesTheActualUnitParallelTensor
