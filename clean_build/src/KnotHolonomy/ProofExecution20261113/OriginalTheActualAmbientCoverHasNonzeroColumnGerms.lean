import KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
import KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit
import KnotHolonomy.ProofExecution20261113.OriginalTwoOrbifoldRowsSupplyTheActualAxisPotential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 230000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle Matrix InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
open KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature
open KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
open KnotHolonomy.ProofExecution20261113.OriginalTwoOrbifoldRowsSupplyTheActualAxisPotential
open private derivative_in_line from
  KnotHolonomy.ProofExecution20261113.OriginalOneGlobalEigenvectorReadsTheActualScalarPrimitive
open private actual_adjoint_operator_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit
open private projection_nonzero projection_eigen eigen_cross_multiply principal_column_bound
  projection_bound ColumnFrame.expand ColumnFrame.smoothBasis ColumnFrame.smoothCoord
  ColumnFrame.basisCoord ColumnFrame.basisNorm ColumnFrame.coordBound ColumnFrame.smoothScale from
  KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
open private first_column_solution project_parallel numerator_identity smoothReadD from
  KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualAmbientCoverHasNonzeroColumnGerms

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

variable {E : FramedSU2Bundle.{u} d G}

def denominator (s : SectionOf E) (L : Eval E) := fun q => L q (s q)
def scalarDefect (A : Connection E) (r : Coefficient G) (s : SectionOf E)
    (L : Eval E) : Coefficient G := relative (denominator s L) (readD A s L) r

def Usable (A : Connection E) (n : Axis E) (r : Coefficient G)
    (s : SectionOf E) (L : Eval E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Smooth s ∧ SmoothEval L ∧
    (∀ q, axisMap n q (s q) = Complex.I • s q) ∧
    (∀ (q : ASDGeometry.Complement G) (v : Direction G q),
      L q (s q) • A.val.val s q v = readD A s L q v • s q) ∧
    ∀ q, L q (s q) ≠ 0 → exactNear (scalarDefect A r s L) q

def columnForm (C : ColumnFrame E) (B : Connection E) :=
  readD B (C.basisSection 0) (C.coord 0)

private theorem explicit_diagonal (C : ColumnFrame E) (J : Axis E) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let T := fun (q : P) (v : E.Fiber q) =>
      (E.outer (⟨q.val,v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    (∀ (q : P) (v : E.Fiber q), C.read q v = T q v) →
    (∀ (q : P) (w : E.Fiber q), T q (axisMap J q w) = Complex.I •
      ((2 : ℂ) • (T q w 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - T q w)) →
    ∀ (q : P) (w : E.Fiber q),
      axisMap J q w = Complex.I • ((2 : ℂ) • (C.coord 0 q w • C.basisSection 0 q) - w) := by
  intro P T hC hJ q w
  apply (C.read q).injective
  rw [hC,hJ,map_smul,map_sub,map_smul,map_smul]
  change _ = Complex.I • ((2 : ℂ) • (C.read q w 0 • C.read q
    ((C.read q).symm (EuclideanSpace.basisFun (Fin 2) ℂ 0))) - C.read q w)
  rw [LinearIsometryEquiv.apply_symm_apply,hC]

private theorem some_column (C : ColumnFrame E) (n : Axis E) (hc : NoncentralAxis n)
    (q : ASDGeometry.Complement G) :
    ∃ i j, C.coord j q (projected n (C.basisSection i) q) ≠ 0 := by
  by_contra! h
  obtain ⟨v,hv⟩ := projection_nonzero (axisMap n q) (hc q).2
  have he (i : Fin 2) : twiceProjection (axisMap n q) (C.basisSection i q) = 0 := by
    let w := projected n (C.basisSection i) q
    have h0 : C.coord 0 q w = 0 := h i 0
    have h1 : C.coord 1 q w = 0 := h i 1
    have hq := ColumnFrame.expand C q w
    rw [h0,h1,zero_smul,zero_smul,add_zero] at hq
    exact hq.symm
  apply hv
  conv_lhs => rw [← ColumnFrame.expand C q v]
  rw [map_add,map_smul,map_smul,he 0,he 1,smul_zero,smul_zero,add_zero]

private theorem all_projected_columns :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    S.GeometryConditions →
    ∀ (C : ColumnFrame E) (A B : Connection E) (n J : Axis E)
      (F Z : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
      axisParallel n A → axisParallel J B →
      (∀ q, ‖n q 0‖ = 1) →
      (∀ (q : P) (w : E.Fiber q), axisMap n q (axisMap n q w) = -w) →
      (∀ (q : P) (w : E.Fiber q),
        axisMap J q w = Complex.I • ((2 : ℂ) • (C.coord 0 q w • C.basisSection 0 q) - w)) →
      (∀ᵐ q ∂S.measure, ∀ v : Fin 2 → Direction G q,
        Z q v = ⟪n q 0,F q v⟫_ℝ • J q 0) →
      NoncentralAxis n ∧
      parallelWith B (columnForm C B) (C.basisSection 0) ∧
      ∀ i j : Fin 2, Usable A n (columnForm C B)
        (projected n (C.basisSection i)) (C.coord j) := by
  intro K disk ν omega S G P E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hS C A B n J F Z hF hZ hna hjb hn hsq hj hzj
  obtain ⟨hns,hfn⟩ :=
    OriginalAParallelUnitDirectionForcesItsWholeActualCurvatureOntoTheSameLine.a_parallel_unit_direction_forces_its_whole_actual_curvature_onto_the_same_line
      S A n F hna hn hF
  obtain ⟨hfirst,hej⟩ := first_column_solution C B J hjb hj
  refine ⟨hns,hfirst,?_⟩
  intro i j
  let e := C.basisSection 0
  let s := projected n (C.basisSection i)
  let L := C.coord j
  let M := C.coord 0
  let z := readD A s L
  let r := readD B e M
  let h := denominator s L
  have he : Smooth e := ColumnFrame.smoothBasis C 0
  have hs : Smooth s := (project_parallel C A n hna _ (ColumnFrame.smoothBasis C i)).1
  have hL : SmoothEval L := ColumnFrame.smoothCoord C j
  have hM : SmoothEval M := ColumnFrame.smoothCoord C 0
  have hsn (q : P) : axisMap n q (s q) = Complex.I • s q :=
    projection_eigen _ (hsq q) _
  have hline (q : P) (v : Direction G q) :
      h q • A.val.val s q v = z q v • s q :=
    eigen_cross_multiply (axisMap n q) (hns q).1 (hns q).2 (L q)
      (s q) (A.val.val s q v) (hsn q)
      (derivative_in_line E A n s hs (hna s hs).2 hsn q v)
  refine ⟨hs,hL,hsn,hline,?_⟩
  have hsame : ∀ X Y : OriginalTheSignedAxesSupplyTheSameColumnCurvature.Field G, Test X → Test Y → ∀ q,
      columnCurvature A s L X Y q = L q (s q) * curlRead (readD B e M) X Y q :=
    same_curvature_on_the_column S hS A B n J F Z s e L M hs he hL hM hF hZ
      hfn hzj hsn hej (ColumnFrame.basisCoord C 0) hfirst
  have hc : numeratorClosed h z r := by
    intro X Y hX hY q
    have heq := numerator_identity A s L hs hL hline X Y hX hY q
    rw [hsame X Y hX hY q] at heq
    exact heq
  exact relative_potential h z r (hL s hs) (smoothReadD A s L hs hL)
    (smoothReadD B e M he hM) hc

private theorem principal_estimate (C : ColumnFrame E) (R : E.NativeConnection)
    (H : ASDAdjoint.Geometry E) (A B : Connection E) (n J : Axis E)
    (a b : ASDAdjoint.CovariantTensor E 1) (c : Completion.Ambient d → ℝ)
    (hc : Continuous c) (haxis : ∀ s, c (Completion.surfaceMap d s) = 1)
    (hpair : ∀ q : ASDGeometry.Complement G, c q.val = ⟪n q 0,J q 0⟫_ℝ)
    (hn : ∀ q, ‖n q 0‖ = 1) (hj : ∀ q, ‖J q 0‖ = 1)
    (he : ∀ q, axisMap J q (C.basisSection 0 q) = Complex.I • C.basisSection 0 q)
    (hA : A.val.val = ASDAdjoint.addToConnection E R a)
    (hB : B.val.val = ASDAdjoint.addToConnection E R b)
    (hpar : axisParallel n A)
    (hfirst : parallelWith B (columnForm C B) (C.basisSection 0)) :
    let P := ASDGeometry.Complement G
    let s := projected n (C.basisSection 0)
    let L := C.coord 0
    let α := scalarDefect A (columnForm C B) s L
    ∃ (O : Set (Completion.Ambient d)) (D : ℝ), IsOpen O ∧
      (∀ y, Completion.surfaceMap d y ∈ O) ∧ 0 ≤ D ∧
      ∀ q : P, q.val ∈ O → 1 < ‖L q (s q)‖ ∧
        ∀ v : Direction G q, ‖α q v‖ ≤ D * ‖(a q - b q) (fun _ => v)‖ := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  intro P s L α
  let k := ‖ASDAdjoint.AdjointFiber.endInclusion SU2Model‖
  have hk : 0 ≤ k := norm_nonneg (ASDAdjoint.AdjointFiber.endInclusion SU2Model)
  let O := {x : Completion.Ambient d | k^2 * (2 - 2*c x) < 1}
  have hO : IsOpen O := isOpen_lt
    (continuous_const.mul (continuous_const.sub (continuous_const.mul hc))) continuous_const
  have hs (y : Completion.Surface d) : Completion.surfaceMap d y ∈ O := by
    change k^2 * (2 - 2*c (Completion.surfaceMap d y)) < 1
    rw [haxis]
    norm_num
  refine ⟨O,(1+k)*k,hO,hs,by positivity,?_⟩
  intro q hq
  let e := C.basisSection 0
  let T := axisMap n q
  let r := columnForm C B
  have hT (w : E.Fiber q) : ‖T w‖ ≤ k * ‖w‖ := by
    have h := actual_adjoint_operator_bound E H q (n q 0) w
    rw [hn,mul_one] at h
    exact h
  have hclose : ‖axisMap n q (e q) - axisMap J q (e q)‖ < 1 := by
    have h := actual_adjoint_operator_bound E H q (n q 0 - J q 0) (C.basisSection 0 q)
    rw [ColumnFrame.basisNorm C,mul_one] at h
    apply h.trans_lt
    apply (sq_lt_sq₀ (mul_nonneg hk (norm_nonneg _)) (zero_le_one' ℝ)).mp
    change k^2 * (2 - 2*c q.val) < 1 at hq
    rw [hpair] at hq
    rw [mul_pow,norm_sub_sq_real,hn,hj,one_pow]
    convert hq using 1
    ring
  have hh : 1 < ‖L q (s q)‖ :=
    principal_column_bound T (axisMap J q) (L q) (e q) (ColumnFrame.coordBound C 0 q)
      (ColumnFrame.basisCoord C 0 q) (he q) hclose
  have hnz : L q (s q) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hh)
  refine ⟨hh,?_⟩
  intro v
  let a₀ := (a q - b q) (fun _ => v)
  let w := ASDAdjoint.AdjointFiber.toEnd _ a₀ (e q)
  have hw : ‖w‖ ≤ k * ‖a₀‖ := by
    have h := actual_adjoint_operator_bound E H q a₀ (C.basisSection 0 q)
    rw [ColumnFrame.basisNorm C,mul_one] at h
    exact h
  have hD : A.val.val e q v = r q v • e q + w := by
    rw [← hfirst q v,hA,hB,ASDAdjoint.addToConnection_apply,ASDAdjoint.addToConnection_apply]
    change _ = _ + (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (e q) -
      ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) (e q))
    abel
  have hsD : A.val.val s q v = r q v • s q + twiceProjection T w := by
    have hd := (project_parallel C A n hpar e (ColumnFrame.smoothBasis C 0)).2 q v
    rw [hD,map_add,map_smul] at hd
    exact hd
  have heq : α q v = (L q (s q))⁻¹ * L q (twiceProjection T w) := by
    change (L q (s q))⁻¹ * L q (A.val.val s q v) - r q v = _
    rw [hsD,map_add,map_smul,smul_eq_mul,mul_add,mul_left_comm,inv_mul_cancel₀ hnz,mul_one]
    abel
  rw [heq,norm_mul,norm_inv]
  calc
    _ ≤ 1 * ‖L q (twiceProjection T w)‖ :=
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hh.le) (norm_nonneg _)
    _ ≤ (1+k) * ‖w‖ := by
      rw [one_mul]
      exact (ColumnFrame.coordBound C 0 q _).trans (projection_bound T k hT w)
    _ ≤ (1+k) * (k*‖a₀‖) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

def ColumnGerm (A : Connection E) (n : Axis E) (r : Coefficient G)
    (u : SectionOf E) (p : ASDGeometry.Complement G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∃ t : SectionOf E, Smooth t ∧
    ∀ᶠ q in 𝓝 p, t q = u q ∧ t q ≠ 0 ∧ axisMap n q (t q) = Complex.I • t q ∧
      ∀ v : Direction G q, A.val.val t q v = r q v • t q

private theorem scalar_germ {P : Type u} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (p : P) (f : P → ℂ) (h : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q) :
    ∃ g : P → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp h
  refine ⟨fun q => χ q • f q,?_,?_⟩
  · intro q
    by_cases hq : q ∈ tsupport χ
    · exact χ.contMDiffAt.smul (hχ hq)
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with y hy
      have he : χ y = 0 := notMem_support.mp (fun hh => hy (subset_closure hh))
      rw [he,zero_smul]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    change χ y = 1 at hy
    rw [hy,one_smul]

private theorem phase_derivative {P : Type u} [TopologicalSpace P]
    [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (f : P → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f)
    (q : P) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun p => Complex.exp (-f p)) q v =
      -(mvfderiv (𝓡 4) f q v) * Complex.exp (-f q) := by
  have h₀ := (Complex.hasDerivAt_exp ((-f) q)).hasFDerivAt.restrictScalars ℝ
  have hd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Complex.exp ((-f) q) :=
    h₀.differentiableAt.mdifferentiableAt
  have h := mvfderiv_comp_apply q hd (hf.neg.mdifferentiable (by simp) q) v
  rw [mvfderiv_eq_fderiv,h₀.fderiv] at h
  change mvfderiv (𝓡 4) (fun p => Complex.exp (-f p)) q v =
    mvfderiv (𝓡 4) (-f) q v * Complex.exp (-f q) at h
  rw [mvfderiv_neg] at h
  exact h

private theorem germ_of_exact_defect (C : ColumnFrame E) (A : Connection E) (n : Axis E)
    (r : Coefficient G) (s : SectionOf E) (L : Eval E)
    (hs : Usable A n r s L) (f : ASDGeometry.Complement G → ℂ) (p : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ᶠ q in 𝓝 p, L q (s q) ≠ 0 ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ f q ∧
      mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q = scalarDefect A r s L q) →
    ColumnGerm A n r (fun q => Complex.exp (-f q) • s q) p := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro h
  obtain ⟨g,hg,he⟩ := scalar_germ p f (h.mono fun _ hq => hq.2.1)
  let c := fun q => Complex.exp (-g q)
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ c :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contMDiff.comp hg.neg
  obtain ⟨hsm,_,hev,hline,_⟩ := hs
  refine ⟨fun q => c q • s q,ColumnFrame.smoothScale C c s hc hsm,?_⟩
  filter_upwards [h,eventually_eventually_nhds.mpr he] with q hq heq
  have hgf : g =ᶠ[𝓝 q] f := heq
  have hsn : s q ≠ 0 := fun h0 => hq.1 (by rw [h0,map_zero])
  refine ⟨by change Complex.exp (-g q) • s q = _; rw [hgf.self_of_nhds],
    smul_ne_zero (Complex.exp_ne_zero _) hsn,?_,?_⟩
  · rw [map_smul,hev,smul_comm]
  intro v
  have hd : mvfderiv (𝓡 4) g q v = (L q (s q))⁻¹ * readD A s L q v - r q v := by
    calc
      _ = mfderiv (𝓡 4) 𝓘(ℝ,ℂ) f q v :=
        DFunLike.congr_fun (hgf.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℂ))) v
      _ = _ := DFunLike.congr_fun hq.2.2 v
  have hdc : mvfderiv (𝓡 4) c q v = -(mvfderiv (𝓡 4) g q v) * c q :=
    phase_derivative g hg q v
  have hdv : A.val.val s q v = (L q (s q))⁻¹ • readD A s L q v • s q := by
    rw [← hline q v,inv_smul_smul₀ hq.1]
  rw [A.property.1 c s hc hsm,hdv,hdc,hd]
  simp only [smul_smul,← add_smul]
  congr 1
  ring

theorem an_ambient_cover_with_actual_columns :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ a b : ASDAdjoint.CovariantTensor E 1,
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 b →
    ∀ (C : ColumnFrame E) (A : Connection E) (n : Axis E) (r : Coefficient G),
      NoncentralAxis n →
      (∀ i j : Fin 2,
        let t := projected n (C.basisSection i);
        let M := C.coord j;
        Smooth t ∧ SmoothEval M ∧
        (∀ q, axisMap n q (t q) = Complex.I • t q) ∧
        (∀ (q : P) (v : Direction G q),
          M q (t q) • A.val.val t q v = readD A t M q v • t q) ∧
        ∀ q, M q (t q) ≠ 0 →
          exactNear (relative (fun z => M z (t z)) (readD A t M) r) q) →
    let s := projected n (C.basisSection 0)
    let L := C.coord 0
    let α := relative (fun q => L q (s q)) (readD A s L) r
    ∀ (O : Set (Completion.Ambient disk)) (D : ℝ), IsOpen O →
      (∀ y, Completion.surfaceMap disk y ∈ O) → 0 ≤ D →
      (∀ q : P, q.val ∈ O → 1 < ‖L q (s q)‖ ∧
        ∀ v : Direction G q, ‖α q v‖ ≤ D * ‖(a q - b q) (fun _ => v)‖) →
    ∀ x : Completion.Ambient disk, ∃ (V : Set (Completion.Ambient disk)) (u : SectionOf E),
      IsOpen V ∧ x ∈ V ∧ ∀ q : P, q.val ∈ V → ∃ t : SectionOf E, Smooth t ∧
        ∀ᶠ z in 𝓝 q, t z = u z ∧ t z ≠ 0 ∧ axisMap n z (t z) = Complex.I • t z ∧
          ∀ v : Direction G z, A.val.val t z v = r z v • t z := by
  intro K disk ν omega S G P E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν a b hoa hob C A n r hns hgood s L α O D ho hs hd hbound x
  by_cases h : x ∈ Set.range (Completion.surfaceMap disk)
  · obtain ⟨y,rfl⟩ := h
    have hne (q : P) (hq : q.val ∈ O) : L q (s q) ≠ 0 :=
      norm_pos_iff.mp (zero_lt_one.trans (hbound q hq).1)
    have hreg (q : P) (hq : q.val ∈ O) : exactNear α q :=
      (hgood 0 0).2.2.2.2 q (hne q hq)
    obtain ⟨V,f,hv,hv0,hvo,hf⟩ :=
      axis_potential_from_the_two_orbifold_rows S hν a b hoa hob α O y D hd ho (hs y)
        (fun q hq => ⟨hreg q hq,(hbound q hq).2⟩)
    refine ⟨V,(fun q => Complex.exp (-f q) • s q),hv,hv0,?_⟩
    intro q hq
    apply germ_of_exact_defect C A n r s L (hgood 0 0) f q
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hv.mem_nhds hq)]
      with z hz
    exact ⟨hne z (hvo hz),hf z hz⟩
  · let p : P := ⟨x,h⟩
    obtain ⟨i,j,hij⟩ := some_column C n hns p
    let t := projected n (C.basisSection i)
    let M := C.coord j
    have ht : Usable A n r t M := hgood i j
    obtain ⟨W,f,hw,hp,hf⟩ := ht.2.2.2.2 p hij
    let V := W ∩ {q : P | M q (t q) ≠ 0}
    have hv : IsOpen V := hw.inter
      (isOpen_ne_fun (ht.2.1 t ht.1).continuous continuous_const)
    refine ⟨Subtype.val '' V,fun q => Complex.exp (-f q) • t q,
      G.complementOpen.isOpen.isOpenMap_subtype_val V hv,⟨p,⟨hp,hij⟩,rfl⟩,?_⟩
    rintro q ⟨z,hz,hzq⟩
    have he : z = q := Subtype.ext hzq
    subst z
    apply germ_of_exact_defect C A n r t M ht f q
    filter_upwards [hv.mem_nhds hz] with y hy
    exact ⟨hy.2,hf y hy.1⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ a b : ASDAdjoint.CovariantTensor E 1,
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 b →
    ∀ (C : ColumnFrame E) (A : Connection E) (n : Axis E) (r : Coefficient G),
      NoncentralAxis n →
      (∀ i j : Fin 2,
        let t := projected n (C.basisSection i);
        let M := C.coord j;
        Smooth t ∧ SmoothEval M ∧
        (∀ q, axisMap n q (t q) = Complex.I • t q) ∧
        (∀ (q : P) (v : Direction G q),
          M q (t q) • A.val.val t q v = readD A t M q v • t q) ∧
        ∀ q, M q (t q) ≠ 0 →
          exactNear (relative (fun z => M z (t z)) (readD A t M) r) q) →
    let s := projected n (C.basisSection 0)
    let L := C.coord 0
    let α := relative (fun q => L q (s q)) (readD A s L) r
    ∀ (O : Set (Completion.Ambient disk)) (D : ℝ), IsOpen O →
      (∀ y, Completion.surfaceMap disk y ∈ O) → 0 ≤ D →
      (∀ q : P, q.val ∈ O → 1 < ‖L q (s q)‖ ∧
        ∀ v : Direction G q, ‖α q v‖ ≤ D * ‖(a q - b q) (fun _ => v)‖) →
    ∀ x : Completion.Ambient disk, ∃ (V : Set (Completion.Ambient disk)) (u : SectionOf E),
      IsOpen V ∧ x ∈ V ∧ ∀ q : P, q.val ∈ V → ∃ t : SectionOf E, Smooth t ∧
        ∀ᶠ z in 𝓝 q, t z = u z ∧ t z ≠ 0 ∧ axisMap n z (t z) = Complex.I • t z ∧
          ∀ v : Direction G z, A.val.val t z v = r z v • t z := an_ambient_cover_with_actual_columns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualAmbientCoverHasNonzeroColumnGerms
