import KnotHolonomy.ProofExecution20261113.OriginalAParallelUnitDirectionForcesItsWholeActualCurvatureOntoTheSameLine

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
open KnotHolonomy.ProofExecution20261113.OriginalAParallelUnitDirectionForcesItsWholeActualCurvatureOntoTheSameLine
open private originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGlobalEigenvectorReadsTheActualScalarPrimitive

universe u


/-- Take the imaginary part after differentiating the complex coefficient.
The coefficient itself need not have zero real part. -/
private theorem imaginary_derivative
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ f : P → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun p => Complex.imCLM (f p)) q v =
        (mvfderiv (𝓡 4) f q v).im := by
  intro P f hf q v
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hd := (hf q).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) Complex.imCLM (f q) :=
    Complex.imCLM.differentiableAt.mdifferentiableAt
  change mvfderiv (𝓡 4) (Complex.imCLM ∘ f) q v = _
  rw [mvfderiv_comp q hI hd, mvfderiv_eq_fderiv, Complex.imCLM.fderiv]
  rfl

/-- A smooth dual section reads the first covariant derivative as a smooth
complex function along every smooth vector field. -/
private theorem smooth_read
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (U : ASDConfiguration.SmoothSU2Connection E)
    (s : ASDAdjoint.OriginalSection E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ L : ∀ q : P, E.Fiber q →L[ℂ] ℂ,
      ASDAdjoint.SmoothOriginalSection E s →
      (∀ t : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E t →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => L p (t p))) →
    ∀ X : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField X →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => L p (U.val.val s p (X p))) := by
  intro P L hs hL X hX
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  apply hL (fun p => U.val.val s p (X p))
  have h := U.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
  intro p
  exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hX p)

/-- Apply the connection to the eigenvector identity. Parallelism identifies
the left derivative, and the complex Leibniz law gives the right one. -/
private theorem derivative_in_line
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (U : ASDConfiguration.SmoothSU2Connection E)
    (J : ASDAdjoint.CovariantTensor E 0)
    (s : ASDAdjoint.OriginalSection E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    let R := fun (p : P) => ASDAdjoint.AdjointFiber.toEnd _ (J p 0) (s p)
    ASDAdjoint.SmoothOriginalSection E s →
    (∀ (q : P) (v : Tan q), U.val.val R q v =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (U.val.val s q v)) →
    (∀ q, R q = Complex.I • s q) →
    ∀ (q : P) (v : Tan q),
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (U.val.val s q v) =
        Complex.I • U.val.val s q v := by
  intro P Tan R hs hpar heig q v
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hR : R = fun p => Complex.I • s p := funext heig
  have h := U.property.1 (fun _ => Complex.I) s contMDiff_const hs q v
  rw [mvfderiv_const, zero_apply, zero_smul, add_zero] at h
  rw [← hpar q v, hR]
  exact h

/-- Read both ordered second derivatives using the same first derivative
coefficient. Only the two scalar products cancel. The bracket stays. -/
private theorem curvature_read
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (U : ASDConfiguration.SmoothSU2Connection E)
    (s : ASDAdjoint.OriginalSection E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    let VF := ASDConfiguration.VectorField (G := G)
    ∀ (L : ∀ q : P, E.Fiber q →L[ℂ] ℂ) (z : ∀ q : P, Tan q →L[ℝ] ℂ),
    ASDAdjoint.SmoothOriginalSection E s →
    (∀ q, L q (s q) = 1) →
    (∀ (q : P) (v : Tan q), L q (U.val.val s q v) = z q v) →
    (∀ (q : P) (v : Tan q), U.val.val s q v = z q v • s q) →
    (∀ X : VF, ASDConfiguration.SmoothVectorField X →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => z p (X p))) →
    ∀ X Y : VF, ASDConfiguration.SmoothVectorField X →
      ASDConfiguration.SmoothVectorField Y → ∀ q : P,
      L q (ASDClosedGraph.nativeCurvatureAction E U.val.val X Y s q) =
        mvfderiv (𝓡 4) (fun p => z p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => z p (X p)) q (Y q) -
        z q (_root_.VectorField.mlieBracket (𝓡 4) X Y q) := by
  intro P Tan VF L z hs hone hread hline hz X Y hX hY q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have ordered (D : VF) (hD : ASDConfiguration.SmoothVectorField D) (v : Tan q) :
      L q (U.val.val (fun p => U.val.val s p (D p)) q v) =
        z q (D q) * z q v + mvfderiv (𝓡 4) (fun p => z p (D p)) q v := by
    have hD' : (fun p => U.val.val s p (D p)) = (fun p => z p (D p) • s p) :=
      funext fun p => hline p (D p)
    have h := U.property.1 (fun p => z p (D p)) s (hz D hD) hs q v
    rw [hD', h, map_add, map_smul, map_smul, hone, hread]
    simp only [smul_eq_mul, mul_one]
    rfl
  unfold ASDClosedGraph.nativeCurvatureAction
  rw [map_sub, map_sub, ordered Y hY, ordered X hX, hread,
    mul_comm (z q (Y q)) (z q (X q)), add_sub_add_left_eq_sub]

/-- Compare the real axis coefficient with its complex eigenvalue using
the normalized dual at a single point. -/
private theorem axis_read
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (J Z : ASDAdjoint.AdjointFiber V) (r : ℝ) (s : V) (L : V →L[ℂ] ℂ)
    (hZ : Z = r • J)
    (hs : ASDAdjoint.AdjointFiber.toEnd V J s = Complex.I • s)
    (hone : L s = 1) :
    L (ASDAdjoint.AdjointFiber.toEnd V Z s) = (r : ℂ) * Complex.I := by
  rw [hZ]
  change L ((r : ℂ) • ASDAdjoint.AdjointFiber.toEnd V J s) = _
  rw [hs, map_smul, map_smul, hone]
  simp only [smul_eq_mul, mul_one]

/-- Imaginary projection commutes with the signed Cartan expression,
including the evaluation on the Lie bracket. -/
private theorem imaginary_curl
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (z : ∀ p : P, Tan p →L[ℝ] ℂ)
      (X Y : ASDConfiguration.VectorField (G := G)) (q : P) (r : ℝ),
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => z p (X p)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => z p (Y p)) →
    mvfderiv (𝓡 4) (fun p => z p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => z p (X p)) q (Y q) -
      z q (_root_.VectorField.mlieBracket (𝓡 4) X Y q) = (r : ℂ) * Complex.I →
    mvfderiv (𝓡 4) (fun p => Complex.imCLM (z p (Y p))) q (X q) -
      mvfderiv (𝓡 4) (fun p => Complex.imCLM (z p (X p))) q (Y q) -
      (z q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)).im = r := by
  intro P Tan z X Y q r hX hY h
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  rw [imaginary_derivative G _ hY, imaginary_derivative G _ hX]
  simpa only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    using congrArg Complex.im h

theorem one_global_eigenvector_reads_the_actual_scalar_primitive :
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
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := G)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    ∀ (U : ASDConfiguration.SmoothSU2Connection E)
      (J : ASDAdjoint.CovariantTensor E 0) (Z : Two),
      par J U → (∀ q, ‖J q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E U.val.val Z →
    ∀ (s : ASDAdjoint.OriginalSection E) (L : ∀ q : P, E.Fiber q →L[ℂ] ℂ),
      ASDAdjoint.SmoothOriginalSection E s →
      (∀ t : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E t →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => L p (t p))) →
      (∀ q, L q (s q) = 1) →
      (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (s q) = Complex.I • s q) →
      (∀ (q : P) (w : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = Complex.I • w →
          w = L q w • s q) →
    ∃ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) ∧
      (∀ X Y : ASDConfiguration.VectorField (G := G),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, Z q ![X q,Y q] = dw l X Y q • J q 0) := by
  intro K disk ν omega S G P E Tan Two par dw U J Z hpar hunit hZ
    s L hs hL hone heig hspan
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
  let VF := ASDConfiguration.VectorField (G := G)
  let z (q : P) : Tan q →L[ℝ] ℂ :=
    ((L q).restrictScalars ℝ).comp (U.val.val s q)
  let l (q : P) : Tan q →L[ℝ] ℝ := Complex.imCLM.comp (z q)
  have hz (X : VF) (hX : ASDConfiguration.SmoothVectorField X) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => z p (X p)) :=
    smooth_read E U s L hs hL X hX
  have hfirst (q : P) (v : Tan q) :
      U.val.val s q v = z q v • s q :=
    hspan q (U.val.val s q v)
      (derivative_in_line E U J s hs (hpar s hs).2 heig q v)
  have hread (q : P) (v : Tan q) : L q (U.val.val s q v) = z q v := rfl
  have haxis :=
    (a_parallel_unit_direction_forces_its_whole_actual_curvature_onto_the_same_line
      S U J Z hpar hunit hZ).2
  refine ⟨l, ?_, ?_⟩
  · intro X hX
    exact Complex.imCLM.contDiff.contMDiff.comp (hz X hX)
  intro X Y hX hY q
  let r : ℝ := ⟪J q 0, Z q ![X q,Y q]⟫_ℝ
  have hZq : Z q ![X q,Y q] = r • J q 0 := haxis q ![X q,Y q]
  have hcoeff :
      L q (ASDClosedGraph.nativeCurvatureAction E U.val.val X Y s q) =
        (r : ℂ) * Complex.I := by
    rw [hZ X Y s hX hY hs q]
    exact axis_read (J q 0) _ r (s q) (L q) hZq (heig q) (hone q)
  have hcurl := curvature_read E U s L z hs hone hread hfirst hz X Y hX hY q
  have hscalar : dw l X Y q = r :=
    imaginary_curl G z X Y q r (hz X hX) (hz Y hY) (hcurl.symm.trans hcoeff)
  rw [hscalar]
  exact hZq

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
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := G)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    ∀ (U : ASDConfiguration.SmoothSU2Connection E)
      (J : ASDAdjoint.CovariantTensor E 0) (Z : Two),
      par J U → (∀ q, ‖J q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E U.val.val Z →
    ∀ (s : ASDAdjoint.OriginalSection E) (L : ∀ q : P, E.Fiber q →L[ℂ] ℂ),
      ASDAdjoint.SmoothOriginalSection E s →
      (∀ t : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E t →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => L p (t p))) →
      (∀ q, L q (s q) = 1) →
      (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (s q) = Complex.I • s q) →
      (∀ (q : P) (w : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = Complex.I • w →
          w = L q w • s q) →
    ∃ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) ∧
      (∀ X Y : ASDConfiguration.VectorField (G := G),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, Z q ![X q,Y q] = dw l X Y q • J q 0) := one_global_eigenvector_reads_the_actual_scalar_primitive.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneGlobalEigenvectorReadsTheActualScalarPrimitive
