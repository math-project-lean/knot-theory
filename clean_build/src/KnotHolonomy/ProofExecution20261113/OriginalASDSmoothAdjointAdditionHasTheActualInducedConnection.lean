import KnotHolonomy.ProofExecution20261113.OriginalRawWithActualSelectedAdjointConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1504:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9a6166a5b6cf_B1504_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open Module KnotHolonomy.Dots.Development.GaugeGeometry
open scoped InnerProductSpace
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

section AlternatingPair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem det_add_left (B : V [⋀^Fin 2]→L[ℂ] ℂ) (x y z : V) :
    B ![x+y,z] = B ![x,z]+B ![y,z] := by
  have h := B.toAlternatingMap.map_update_add ![x,z] 0 x y
  have hxy : Function.update ![x,z] 0 (x+y) = ![x+y,z] := by
    funext i
    fin_cases i <;> simp
  have hx : Function.update ![x,z] 0 x = ![x,z] := by simp
  have hy : Function.update ![x,z] 0 y = ![y,z] := by
    funext i
    fin_cases i <;> simp
  simpa only [hxy,hx,hy,ContinuousAlternatingMap.coe_toAlternatingMap] using h

private theorem det_add_right (B : V [⋀^Fin 2]→L[ℂ] ℂ) (x y z : V) :
    B ![x,y+z] = B ![x,y]+B ![x,z] := by
  have h := B.toAlternatingMap.map_update_add ![x,y] 1 y z
  have hxy : Function.update ![x,y] 1 (y+z) = ![x,y+z] := by
    funext i
    fin_cases i <;> simp
  have hy : Function.update ![x,y] 1 y = ![x,y] := by simp
  have hz : Function.update ![x,y] 1 z = ![x,z] := by
    funext i
    fin_cases i <;> simp
  simpa only [hxy,hy,hz,ContinuousAlternatingMap.coe_toAlternatingMap] using h

private theorem det_smul_left (B : V [⋀^Fin 2]→L[ℂ] ℂ) (c : ℂ) (x y : V) :
    B ![c • x,y] = c * B ![x,y] := by
  have h := B.toAlternatingMap.map_update_smul ![x,y] 0 c x
  have hcx : Function.update ![x,y] 0 (c • x) = ![c • x,y] := by
    funext i
    fin_cases i <;> simp
  have hx : Function.update ![x,y] 0 x = ![x,y] := by simp
  simpa only [hcx,hx,smul_eq_mul,ContinuousAlternatingMap.coe_toAlternatingMap] using h

private theorem det_smul_right (B : V [⋀^Fin 2]→L[ℂ] ℂ) (c : ℂ) (x y : V) :
    B ![x,c • y] = c * B ![x,y] := by
  have h := B.toAlternatingMap.map_update_smul ![x,y] 1 c y
  have hcy : Function.update ![x,y] 1 (c • y) = ![x,c • y] := by
    funext i
    fin_cases i <;> simp
  have hy : Function.update ![x,y] 1 y = ![x,y] := by simp
  simpa only [hcy,hy,smul_eq_mul,ContinuousAlternatingMap.coe_toAlternatingMap] using h

private theorem det_same (B : V [⋀^Fin 2]→L[ℂ] ℂ) (x : V) : B ![x,x] = 0 :=
  B.map_eq_zero_of_eq ![x,x] (by simp) Fin.zero_ne_one

private theorem det_swap (B : V [⋀^Fin 2]→L[ℂ] ℂ) (x y : V) : B ![y,x] = -B ![x,y] := by
  have h := B.toAlternatingMap.map_swap ![x,y] Fin.zero_ne_one
  have hv : ![x,y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y,x] := by
    funext i
    fin_cases i <;> simp
  simpa only [hv,ContinuousAlternatingMap.coe_toAlternatingMap] using h

private theorem basis_two_expansion (e : Basis (Fin 2) ℂ V) (x : V) :
    e.repr x 0 • e 0 + e.repr x 1 • e 1 = x := by
  simpa only [Fin.sum_univ_two] using e.sum_repr x

private theorem det_expansion (B : V [⋀^Fin 2]→L[ℂ] ℂ) (e : Basis (Fin 2) ℂ V) (x y : V) :
    B ![x,y] = (e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0) * B ![e 0,e 1] := by
  conv_lhs =>
    rw [← basis_two_expansion e x,← basis_two_expansion e y]
  rw [det_add_left,det_add_right,det_add_right]
  simp only [det_smul_left,det_smul_right,det_same,mul_zero,zero_add,add_zero,det_swap B (e 0) (e 1)]
  ring

private theorem determinant_trace_action (B : V [⋀^Fin 2]→L[ℂ] ℂ) (e : Basis (Fin 2) ℂ V)
    (L : V →ₗ[ℂ] V) (hTrace : LinearMap.trace ℂ V L = 0) (x y : V) :
    B ![L x,y] + B ![x,L y] = 0 := by
  let m (i j : Fin 2) := e.repr (L (e j)) i
  have htr : m 0 0 + m 1 1 = 0 := by
    simpa only [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, LinearMap.toMatrix_apply, m] using hTrace
  have hL (v : V) (i : Fin 2) :
      e.repr (L v) i = e.repr v 0 * m i 0 + e.repr v 1 * m i 1 := by
    conv_lhs => rw [← basis_two_expansion e v]
    simp [m,smul_eq_mul]
  rw [det_expansion B e (L x) y,det_expansion B e x (L y)]
  simp only [hL]
  calc
    _ = (m 0 0 + m 1 1) *
        (e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0) * B ![e 0,e 1] := by ring
    _ = 0 := by rw [htr,zero_mul,zero_mul]

end AlternatingPair

run_cmd recordBoundary "ACTUAL_RANK_TWO_DETERMINANT_HAS_ZERO_TRACE_DRIFT"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections :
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
  let J := S.adjoint;
  let ad := ASDAdjoint.AdjointModel;
  ∀ a : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor ad a →
    let A := ASDAdjoint.addToConnection E S.reference.val.val a;
    ∃ Aactual : ASDConfiguration.SmoothSU2Connection E,
      Aactual.val.val = A ∧ Nonempty (ASDAdjoint.NativeAdjointConnection E J A)
:= by
  classical
  intro K disk ν omega S G P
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
  intro E J ad a ha A
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  let Aref := S.reference.val.val
  let Tan := TangentSpace (𝓡 4) (M := P)
  let T (q : P) (v : Tan q) : E.Fiber q →L[ℂ] E.Fiber q :=
    ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v))
  have hAdd (σ : ASDAdjoint.OriginalSection E) (q : P) (v : Tan q) :
      A σ q v = Aref σ q v + T q v (σ q) :=
    ASDAdjoint.addToConnection_apply E Aref a σ q v
  have hOne (σ : ASDAdjoint.OriginalSection E) (q : P) (v : Tan q) :
      ASDAdjoint.adjointOneForm E a q (σ q) v = T q v (σ q) := by
    have h := hAdd σ q v
    change Aref σ q v + ASDAdjoint.adjointOneForm E a q (σ q) v =
      Aref σ q v + T q v (σ q) at h
    exact add_left_cancel h
  have hPert (σ : ASDAdjoint.OriginalSection E)
      (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun q => (⟨q,σ q⟩ : TotalSpace SU2Model E.Fiber)) Set.univ) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4 →L[ℝ] SU2Model)) ∞
        (fun q => (⟨q,ASDAdjoint.adjointOneForm E a q (σ q)⟩ :
          TotalSpace (Model 4 →L[ℝ] SU2Model) (fun q => Tan q →L[ℝ] E.Fiber q))) Set.univ := by
    intro q _
    apply ContMDiffAt.contMDiffWithinAt
    rw [Bundle.contMDiffAt_section]
    change ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4 →L[ℝ] SU2Model) ∞
      (fun x => ContinuousLinearMap.inCoordinates (Model 4) Tan SU2Model E.Fiber
        q x q x (ASDAdjoint.adjointOneForm E a x (σ x))) q
    apply contMDiffAt_clm_apply_iff.mpr
    intro w
    let et := trivializationAt (Model 4) Tan q
    let ef := trivializationAt SU2Model E.Fiber q
    let U := et.baseSet
    have hU : IsOpen U := et.open_baseSet
    have hqU : q ∈ U := mem_baseSet_trivializationAt _ _ q
    have hqf : q ∈ ef.baseSet := mem_baseSet_trivializationAt _ _ q
    let X (x : P) : Tan x := et.symmL ℝ x w
    have hX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 4) P)) U := by
      intro x hx
      have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ,Model 4)) (𝓡 4).tangent ∞
          et.toOpenPartialHomeomorph.symm (x,w) :=
        (et.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
          (et.open_target.mem_nhds (et.mem_target.mpr hx))
      have hFrame := he.comp x (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
      apply (hFrame.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hU.mem_nhds hx] with y hy
      change (⟨y,et.symmL ℝ y w⟩ : TangentBundle (𝓡 4) P) =
        et.toOpenPartialHomeomorph.symm (y,w)
      rw [et.symmL_apply hy]
      exact et.mk_symm hy w
    have hAdj := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J a ha U hU
      (fun _ : Fin 1 => X) (fun _ => hX)
    have hAdjAt := (hAdj q hqU).contMDiffAt (hU.mem_nhds hqU)
    have hEnd := J.inclusion_smooth.contMDiffAt.comp q hAdjAt
    have hσAt := (hσ q (Set.mem_univ q)).contMDiffAt (Filter.univ_mem)
    have hAction := hEnd.clm_bundle_apply hσAt
    have hCoord := (ef.contMDiffAt_section_iff (IB := 𝓡 4) hqf).mp hAction
    apply hCoord.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hqU, ef.open_baseSet.mem_nhds hqf] with x hx hxf
    change ContinuousLinearMap.inCoordinates (Model 4) Tan SU2Model E.Fiber
        q x q x (ASDAdjoint.adjointOneForm E a x (σ x)) w =
      (ef (⟨x,T x (X x) (σ x)⟩ : TotalSpace SU2Model E.Fiber)).2
    rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hOne]
    exact ef.continuousLinearMapAt_apply_of_mem (R := ℝ) hxf _
  have hSmooth : CovariantDerivative.ContMDiffCovariantDerivative A ∞ := by
    constructor
    constructor
    intro σ hσ
    have hRef := S.reference.val.property.contMDiff.contMDiff hσ
    have hOther := hPert σ (by simpa using hσ)
    exact hRef.add_section hOther
  run_tac liftM (recordBoundary "SAME_ADDED_ONE_FORM_IS_SMOOTH_IN_THE_ACTUAL_HOM_BUNDLE")
  let ASmooth : E.SmoothConnection := ⟨A,hSmooth⟩
  have hComplex : ASDConfiguration.ComplexLeibniz E ASmooth := by
    intro f σ hf hσ q v
    have hRef := S.reference.property.1 f σ hf hσ q v
    change Aref (fun p => f p • σ p) q v = f q • Aref σ q v +
      (mvfderiv (𝓡 4) f q v) • σ q at hRef
    change A (fun p => f p • σ p) q v = f q • A σ q v +
      (mvfderiv (𝓡 4) f q v) • σ q
    rw [hAdd,hRef,hAdd σ, map_smul, smul_add]
    abel
  have hSkew (q : P) (v : Tan q) (x y : E.Fiber q) :
      inner ℂ (T q v x) y + inner ℂ x (T q v y) = 0 := by
    have hstar : star (T q v) = -T q v := skewAdjoint.mem_iff.mp (a q (fun _ => v)).property.1
    have hadj : (T q v).adjoint = -T q v := by
      simpa only [ContinuousLinearMap.star_eq_adjoint] using hstar
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    simp
  have hHermitian : ASDConfiguration.HermitianCompatible E ASmooth := by
    intro σ τ hσ hτ q v
    have hRef := S.reference.property.2.1 σ τ hσ hτ q v
    change mvfderiv (𝓡 4) (fun p => E.Hermitian p (σ p) (τ p)) q v =
      inner ℂ (Aref σ q v) (τ q) + inner ℂ (σ q) (Aref τ q v) at hRef
    change mvfderiv (𝓡 4) (fun p => E.Hermitian p (σ p) (τ p)) q v =
      inner ℂ (A σ q v) (τ q) + inner ℂ (σ q) (A τ q v)
    rw [hRef,hAdd σ,hAdd τ,inner_add_left,inner_add_right]
    symm
    rw [add_add_add_comm,hSkew,add_zero]
  have hDet : ASDConfiguration.DeterminantCompatible E ASmooth := by
    intro σ τ hσ hτ q v
    have hRef := S.reference.property.2.2 σ τ hσ hτ q v
    let B := E.bundle.determinant q.val
    let e : Basis (Fin 2) ℂ (E.Fiber q) :=
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map
        (VectorBundle.continuousLinearEquivAt ℂ SU2Model E.Fiber q).symm.toLinearEquiv
    have htr : LinearMap.trace ℂ (E.Fiber q) (T q v).toLinearMap = 0 :=
      (a q (fun _ => v)).property.2
    have hCancel := determinant_trace_action B e (T q v).toLinearMap htr (σ q) (τ q)
    change B ![T q v (σ q),τ q] + B ![σ q,T q v (τ q)] = 0 at hCancel
    change mvfderiv (𝓡 4) (fun p => E.Determinant p (σ p) (τ p)) q v =
      B ![Aref σ q v,τ q] + B ![σ q,Aref τ q v] at hRef
    change mvfderiv (𝓡 4) (fun p => E.Determinant p (σ p) (τ p)) q v =
      B ![A σ q v,τ q] + B ![σ q,A τ q v]
    rw [hRef,hAdd σ,hAdd τ,det_add_left,det_add_right]
    symm
    rw [add_add_add_comm,hCancel,add_zero]
  let Aactual : ASDConfiguration.SmoothSU2Connection E :=
    ⟨ASmooth,hComplex,hHermitian,hDet⟩
  run_tac liftM (recordBoundary "EXACT_COMPLEX_HERMITIAN_AND_DETERMINANT_IDENTITIES")
  refine ⟨Aactual,rfl,?_⟩
  exact NativeAdjointConnectionConstruction.inducedConnectionGoal E J Aactual

run_cmd recordBoundary "SAME_AFFINE_SU2_CONNECTION_AND_ITS_ACTUAL_INDUCED_ADJOINT"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
