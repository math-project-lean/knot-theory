import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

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
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
open PhysicalTangentMetric.PhysicalTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNativeCurlOnOneParallelAxisHasItsActualChartEntries

universe u

section Chart

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

/-- The pullback defining a native coordinate field uses the inverse of
the very derivative at which the scalar curl is to be evaluated. -/
private theorem push_coordinate (p : P) (b : Model 4) :
    let c := extChartAt (𝓡 4) p
    let J : TangentSpace (𝓡 4) p →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c p
    J (nativeChartCoordinateField (𝓡 4) p b p) = b := by
  intro c J
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hi : J.IsInvertible := isInvertible_mfderiv_extChartAt (I := 𝓡 4) hp
  have he : nativeChartCoordinateField (𝓡 4) p b p = J.inverse b := rfl
  exact (hi.inverse_apply_eq.mp he.symm).symm

/-- On the actual source the scalar coefficient of a pulled-back constant
field can be read by composing with the chart. The derivative in the
definition of the coefficient is within the chart target. -/
private theorem coefficient_germ (p : P)
    (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (b : Model 4) :
    let c := extChartAt (𝓡 4) p
    let L : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w
    let Y := fun w : Model 4 => (α (c.symm w)).comp (L w)
    let X := nativeChartCoordinateField (𝓡 4) p b
    (fun q => α q (X q)) =ᶠ[𝓝 p] (fun w => Y w b) ∘ c := by
  intro c L Y X
  have hp : p ∈ c.source := mem_extChartAt_source p
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds hp] with q hq
  have hw : c q ∈ c.target := c.map_source hq
  have hX : X (c.symm (c q)) = L (c q) b := by
    unfold L
    rw [mfderivWithin_of_mem_nhds ((isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds hw)]
    exact nativeChartCoordinateField_inverseChart (𝓡 4) p b hw
  change α q (X q) = α (c.symm (c q)) (L (c q) b)
  rw [← hX, c.left_inv hq]

/-- Differentiate a coefficient as a scalar, so no regularity assumption
on a global frame or on an extension outside the target enters the proof. -/
private theorem coefficient_derivative (p : P)
    (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (b : Model 4) :
    let c := extChartAt (𝓡 4) p
    let z := c p
    let J : TangentSpace (𝓡 4) p →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c p
    let L : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w
    let Y := fun w : Model 4 => (α (c.symm w)).comp (L w)
    let X := nativeChartCoordinateField (𝓡 4) p b
    let f := fun q => α q (X q)
    ContDiffOn ℝ ∞ Y c.target →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ) f p ∧
      ∀ u : TangentSpace (𝓡 4) p, mvfderiv (𝓡 4) f p u = fderiv ℝ Y z (J u) b := by
  intro c z J L Y X f hY
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hz : z ∈ c.target := c.map_source hp
  have hYz : ContDiffAt ℝ ∞ Y z :=
    (hY z hz).contDiffAt ((isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds hz)
  let F := fun w : Model 4 => Y w b
  have hF : ContDiffAt ℝ ∞ F z := hYz.clm_apply contDiffAt_const
  have hdF : MDifferentiableAt (𝓡 4) 𝓘(ℝ) F (c p) :=
    hF.contMDiffAt.mdifferentiableAt (by simp)
  have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c p :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 4) p)
  have hdc := hc.mdifferentiableAt (by simp)
  have he : f =ᶠ[𝓝 p] F ∘ c := coefficient_germ p α b
  refine ⟨(hdF.comp p hdc).congr_of_eventuallyEq he, ?_⟩
  intro u
  have hread : fderiv ℝ F z (J u) = fderiv ℝ Y z (J u) b := by
    unfold F
    rw [fderiv_clm_apply (hYz.differentiableAt (by simp)) (differentiableAt_const b)]
    simp
  have hsame : mvfderiv (𝓡 4) f p u = mvfderiv (𝓡 4) (F ∘ c) p u := by
    exact DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ))) u
  rw [hsame, mvfderiv_comp_apply p hdF hdc u, mvfderiv_eq_fderiv]
  exact hread

end Chart

/-- Evaluate the first native jet on two fields differentiable at the
chosen point. Only their germs occur in the covariant step. -/
private theorem native_step
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A : ASDAdjoint.Geometry E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := A.fiberBundle
    letI := A.vectorBundle
    letI := A.smoothBundle
    let ad := ASDAdjoint.AdjointModel
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ad (ASDAdjoint.Fiber E))
      (T : ASDAdjoint.CovariantTensor E 1), SmoothTensor ad T →
      ∀ (p : P) (X W : CovariantSobolev.VectorField (n := 4) (M := P)),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 4) P)) p →
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q => (⟨q, W q⟩ : TangentBundle (𝓡 4) P)) p →
      CovariantSobolev.jetAt ad g D T 1 p ![X p,W p] =
        D (fun q => T q (fun _ => W q)) p (X p) -
          T p (fun _ => leviCivitaFormula g W X p) := by
  intro P
  let := G.ambientCharts
  let := G.ambientManifold
  let := A.fiberBundle
  let := A.vectorBundle
  let := A.smoothBundle
  intro ad g D T hT p X W hX hW
  have hd : ∀ i : Fin 2, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q => (⟨q, (![X,W] i) q⟩ : TangentBundle (𝓡 4) P)) p := by
    intro i
    fin_cases i
    · exact hX
    · exact hW
  have hs := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor
    E A g D T hT p ![X,W] hd
  have hev : (fun i : Fin 2 => (![X,W] i) p) = ![X p,W p] := by
    funext i
    fin_cases i <;> rfl
  have htail (i : Fin 1) : ![X,W] i.succ = W := by
    fin_cases i
    rfl
  have hup (i : Fin 1) : Function.update (fun _ : Fin 1 => W) 0
      (leviCivitaFormula g W X) i = leviCivitaFormula g W X := by
    fin_cases i
    simp
  rw [hev] at hs
  have hj := congrFun
    (AdjointFirstCovariantTensor.firstTensor_full_value E A g D T hT p) ![X p,W p]
  refine hj.symm.trans (hs.symm.trans ?_)
  simp only [covariantStep, htail, Matrix.cons_val_zero, Fin.sum_univ_one, hup]

/-- Along a parallel adjoint axis only the ordinary directional derivative
of the scalar factor survives. The parallelism hypothesis is pointwise. -/
private theorem parallel_product
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A : ASDAdjoint.Geometry E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := A.fiberBundle
    letI := A.vectorBundle
    letI := A.smoothBundle
    let ad := ASDAdjoint.AdjointModel
    ∀ (D : CovariantDerivative (𝓡 4) ad (ASDAdjoint.Fiber E))
      (σ : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E A σ →
    ∀ p : P, (∀ u : TangentSpace (𝓡 4) p, D σ p u = 0) →
    ∀ f : P → ℝ, MDifferentiableAt (𝓡 4) 𝓘(ℝ) f p →
    ∀ u : TangentSpace (𝓡 4) p, D (f • σ) p u = mvfderiv (𝓡 4) f p u • σ p := by
  intro P
  let := G.ambientCharts
  let := G.ambientManifold
  let := A.fiberBundle
  let := A.vectorBundle
  let := A.smoothBundle
  intro ad D σ hσ p hp f hf u
  have hd : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad))
      (fun q => (⟨q, σ q⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) p :=
    (hσ p).mdifferentiableAt (by simp)
  rw [D.isCovariantDerivativeOnUniv.leibniz hd hf]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hp, smul_zero, zero_add, mvfderiv]

/-- The antisymmetric part of the literal covariant jet on native
coordinate fields equals the chart scalar curl times the same axis. -/
theorem the_native_curl_on_one_parallel_axis_has_its_actual_chart_entries :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let D := S.nativeAdjoint;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (T : ASDAdjoint.CovariantTensor E 1)
    (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j → SmoothTensor ad T →
    (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
    ∀ p : P, (∀ u : Tan p, D.val (fun q => j q 0) p u = 0) →
    let c := extChartAt (𝓡 4) p;
    let z := c p;
    let J : Tan p →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c p;
    let L : ∀ w : Model 4, Model 4 →L[ℝ] Tan (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let Y := fun w : Model 4 => (α (c.symm w)).comp (L w);
    let B := fun i : Fin 4 =>
      nativeChartCoordinateField (𝓡 4) p (EuclideanSpace.basisFun (Fin 4) ℝ i) p;
    let Z := CovariantSobolev.jetAt ad g D.val T 1 p;
    ContDiffOn ℝ ∞ Y c.target →
    ∀ i k : Fin 4, Z ![B i,B k] - Z ![B k,B i] =
      (fderiv ℝ Y z (J (B i)) (J (B k)) - fderiv ℝ Y z (J (B k)) (J (B i))) • j p 0
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E g ad D Tan j T α hj hT haxis p hpar c z J L Y B Z hY
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let X (i : Fin 4) : CovariantSobolev.VectorField (n := 4) (M := P) :=
    nativeChartCoordinateField (𝓡 4) p (b i)
  let σ : ASDAdjoint.Section E := fun q => j q 0
  let f := fun (k : Fin 4) (q : P) => α q (X k q)
  have hσ : ASDAdjoint.SmoothSection E S.adjoint σ :=
    original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint j hj
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hX (i : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q => (⟨q, X i q⟩ : TangentBundle (𝓡 4) P)) p :=
    (LeviCivitaSmooth.coordinateField_smoothAt p (b i) hp).mdifferentiableAt (by simp)
  have hJ (i : Fin 4) : J (B i) = b i := push_coordinate p (b i)
  have hsection (k : Fin 4) :
      (fun q => T q (fun _ => X k q)) = f k • σ := by
    funext q
    exact haxis q (fun _ => X k q)
  have hdir (i k : Fin 4) :
      D.val (fun q => T q (fun _ => X k q)) p (B i) =
        fderiv ℝ Y z (J (B i)) (J (B k)) • σ p := by
    have hcoeff : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f k) p ∧
        ∀ u : Tan p, mvfderiv (𝓡 4) (f k) p u = fderiv ℝ Y z (J u) (b k) :=
      coefficient_derivative p α (b k) hY
    rw [hsection k, parallel_product E S.adjoint D.val σ hσ p hpar (f k) hcoeff.1,
      hcoeff.2, hJ k]
  have hjet (i k : Fin 4) :
      Z ![B i,B k] =
        fderiv ℝ Y z (J (B i)) (J (B k)) • σ p -
          T p (fun _ => leviCivitaFormula g (X k) (X i) p) := by
    have hs := native_step E S.adjoint g D.val T hT p (X i) (X k) (hX i) (hX k)
    exact hs.trans (congrArg (fun y => y -
      T p (fun _ => leviCivitaFormula g (X k) (X i) p)) (hdir i k))
  -- Torsion-freeness and the actual vanishing bracket cancel the two
  -- connection corrections without introducing any tangent norm.
  have hsym (i k : Fin 4) :
      leviCivitaFormula g (X k) (X i) p = leviCivitaFormula g (X i) (X k) p := by
    apply sub_eq_zero.mp
    exact (LeviCivitaKoszul.torsion_free g p (X i) (X k) (hX i) (hX k)).trans
      (nativeChartCoordinateField_mlieBracket (𝓡 4) p (b i) (b k) hp)
  intro i k
  rw [hjet i k, hjet k i, hsym i k, sub_sub_sub_cancel_right, sub_smul]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let D := S.nativeAdjoint;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (T : ASDAdjoint.CovariantTensor E 1)
    (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j → SmoothTensor ad T →
    (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
    ∀ p : P, (∀ u : Tan p, D.val (fun q => j q 0) p u = 0) →
    let c := extChartAt (𝓡 4) p;
    let z := c p;
    let J : Tan p →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c p;
    let L : ∀ w : Model 4, Model 4 →L[ℝ] Tan (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let Y := fun w : Model 4 => (α (c.symm w)).comp (L w);
    let B := fun i : Fin 4 =>
      nativeChartCoordinateField (𝓡 4) p (EuclideanSpace.basisFun (Fin 4) ℝ i) p;
    let Z := CovariantSobolev.jetAt ad g D.val T 1 p;
    ContDiffOn ℝ ∞ Y c.target →
    ∀ i k : Fin 4, Z ![B i,B k] - Z ![B k,B i] =
      (fderiv ℝ Y z (J (B i)) (J (B k)) - fderiv ℝ Y z (J (B k)) (J (B i))) • j p 0 := the_native_curl_on_one_parallel_axis_has_its_actual_chart_entries.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheNativeCurlOnOneParallelAxisHasItsActualChartEntries
