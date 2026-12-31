import KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons
import KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic

noncomputable section

open Set Function Filter MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff Manifold Topology InnerProductSpace Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
open KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualBanachCubic
open KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.B2870SameNativeUnperturbedCSVariations

def ExpectedUnperturbedNativeB2870 : Prop :=
  ∀ (s : TargetSetup),
    let U := s.BanachSpace
    let K := s.x.representative
    let A := targetReference s.x
    let hn : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
    ∃ (C : ℝ) (Q : U →L[ℝ] U →L[ℝ] ℝ) (T : CubicForm U)
      (hcs : ChernSimonsRealizationGoal K s.degree s.exponent s.degree_ne_zero A s.order),
      let F := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
      0 ≤ C ∧ NativePhysicalL4At s C ∧ OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric U T ∧
      (∀ u : U, F u = -(1 / (4 * Real.pi ^ 2)) * (Q u u + (2 / 3 : ℝ) * T ![u,u,u])) ∧
      (∀ u : U, HasFDerivAt F (fderiv ℝ F u) u ∧
        HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) u) u) ∧
      (∀ u h : U, fderiv ℝ F u h =
        -(1 / (4 * Real.pi ^ 2)) * (Q h u + Q u h + 2 * T ![u,u,h])) ∧
      (∀ u h k : U, fderiv ℝ (fderiv ℝ F) u h k =
        -(1 / (4 * Real.pi ^ 2)) * (Q h k + Q k h + 4 * T ![u,h,k])) ∧
      HasFDerivAt F (0 : U →L[ℝ] ℝ) 0

section NativePolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def read3 (T : CubicForm E) (a b c : E) : ℝ := T ![a,b,c]

private theorem vadd0 (T : CubicForm E) (a b x y : E) :
    read3 T (a+b) x y = read3 T a x y + read3 T b x y := by
  have he (q : E) : Function.update (![a,x,y] : Fin 3 → E) 0 q = ![q,x,y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,read3] using T.map_update_add (![a,x,y] : Fin 3 → E) 0 a b

private theorem vadd1 (T : CubicForm E) (a b x y : E) :
    read3 T x (a+b) y = read3 T x a y + read3 T x b y := by
  have he (q : E) : Function.update (![x,a,y] : Fin 3 → E) 1 q = ![x,q,y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,read3] using T.map_update_add (![x,a,y] : Fin 3 → E) 1 a b

private theorem vadd2 (T : CubicForm E) (a b x y : E) :
    read3 T x y (a+b) = read3 T x y a + read3 T x y b := by
  have he (q : E) : Function.update (![x,y,a] : Fin 3 → E) 2 q = ![x,y,q] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,read3] using T.map_update_add (![x,y,a] : Fin 3 → E) 2 a b

private theorem vsmul0 (T : CubicForm E) (r : ℝ) (a x y : E) :
    read3 T (r • a) x y = r * read3 T a x y := by
  have he (q : E) : Function.update (![a,x,y] : Fin 3 → E) 0 q = ![q,x,y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,smul_eq_mul,read3] using T.map_update_smul (![a,x,y] : Fin 3 → E) 0 r a

private theorem vsmul1 (T : CubicForm E) (r : ℝ) (a x y : E) :
    read3 T x (r • a) y = r * read3 T x a y := by
  have he (q : E) : Function.update (![x,a,y] : Fin 3 → E) 1 q = ![x,q,y] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,smul_eq_mul,read3] using T.map_update_smul (![x,a,y] : Fin 3 → E) 1 r a

private theorem vsmul2 (T : CubicForm E) (r : ℝ) (a x y : E) :
    read3 T x y (r • a) = r * read3 T x y a := by
  have he (q : E) : Function.update (![x,y,a] : Fin 3 → E) 2 q = ![x,y,q] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,smul_eq_mul,read3] using T.map_update_smul (![x,y,a] : Fin 3 → E) 2 r a

private theorem vzero0 (T : CubicForm E) (x y : E) : read3 T 0 x y = 0 := by
  simpa only [zero_smul,zero_mul] using vsmul0 T 0 (0 : E) x y

private theorem read3Line (T : CubicForm E)
    (hs : OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric E T) (u h : E) (t : ℝ) :
    read3 T (u+t•h) (u+t•h) (u+t•h) =
      read3 T u u u + t*(3*read3 T u u h) + t^2*(3*read3 T h h u) + t^3*read3 T h h h := by
  have h1 : read3 T h u u = read3 T u u h := (hs h u u).1.trans (hs u h u).2
  have h2 : read3 T u h u = read3 T u u h := (hs u h u).2
  have h3 : read3 T h u h = read3 T h h u := (hs h u h).2
  have h4 : read3 T u h h = read3 T h h u := (hs u h h).1.trans h3
  simp only [vadd0,vadd1,vadd2,vsmul0,vsmul1,vsmul2,h1,h2,h3,h4]
  ring

private theorem read3TwoLine (T : CubicForm E)
    (hs : OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric E T) (u h k : E) (t : ℝ) :
    read3 T (u+t•h) (u+t•h) k =
      read3 T u u k + t*(2*read3 T u h k) + t^2*read3 T h h k := by
  have hx : read3 T h u k = read3 T u h k := (hs h u k).1
  simp only [vadd0,vadd1,vsmul0,vsmul1,hx]
  ring

private theorem qdiagLine (Q : E →L[ℝ] E →L[ℝ] ℝ) (u h : E) (t : ℝ) :
    Q (u+t•h) (u+t•h) =
      Q u u + t*(Q h u+Q u h) + t^2*Q h h := by
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem qTwoSidesLine (Q : E →L[ℝ] E →L[ℝ] ℝ) (u h k : E) (t : ℝ) :
    Q k (u+t•h) + Q (u+t•h) k = Q k u + Q u k + t*(Q h k+Q k h) := by
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private def nativeScale : ℝ := -(1 / (4 * Real.pi ^ 2))

private theorem derivAtZeroCubic (c0 c1 c2 c3 : ℝ) :
    HasDerivAt (fun t : ℝ => c0+t*c1+t^2*c2+t^3*c3) c1 0 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id (0 : ℝ)
  have h := (((hasDerivAt_const (0 : ℝ) c0).add (ht.mul_const c1)).add
      ((ht.pow 2).mul_const c2)).add ((ht.pow 3).mul_const c3)
  convert h using 1 <;> norm_num

private theorem readActualFDerivOnLine
    {f : E → ℝ} {D : E →L[ℝ] ℝ} {u : E}
    (hf : HasFDerivAt f D u) (h : E) :
    HasDerivAt (fun t : ℝ => f (u+t•h)) (D h) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id (0 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => u+t•h) h 0 := by
    simpa only [one_smul] using (ht.smul_const h).const_add u
  have hx : HasFDerivAt f D ((fun t : ℝ => u+t•h) 0) := by
    simpa only [zero_smul,add_zero] using hf
  simpa only [Function.comp_def] using hx.comp_hasDerivAt (0 : ℝ) hline

private theorem actualNormalizedCSFirst (Q : E →L[ℝ] E →L[ℝ] ℝ) (T : CubicForm E) (F : E → ℝ)
    (hs : OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric E T)
    (hForm : ∀ u, F u = nativeScale * (Q u u + (2/3 : ℝ)*read3 T u u u))
    (hF : ∀ u, HasFDerivAt F (fderiv ℝ F u) u) (u h : E) :
    fderiv ℝ F u h = nativeScale*(Q h u+Q u h+2*read3 T u u h) := by
  let c0 := nativeScale*(Q u u+(2/3 : ℝ)*read3 T u u u)
  let c1 := nativeScale*(Q h u+Q u h+2*read3 T u u h)
  let c2 := nativeScale*(Q h h+2*read3 T h h u)
  let c3 := nativeScale*((2/3 : ℝ)*read3 T h h h)
  have He : (fun t : ℝ => F (u+t•h)) = fun t => c0+t*c1+t^2*c2+t^3*c3 := by
    funext t
    rw [hForm,qdiagLine,read3Line T hs]
    dsimp only [c0,c1,c2,c3]
    ring
  have HP := derivAtZeroCubic c0 c1 c2 c3
  have HA := readActualFDerivOnLine (hF u) h
  rw [He] at HA
  exact HA.unique HP

private theorem actualNormalizedCSSecond (Q : E →L[ℝ] E →L[ℝ] ℝ) (T : CubicForm E) (F : E → ℝ)
    (hs : OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric E T)
    (hSecond : Differentiable ℝ (fderiv ℝ F))
    (hFirst : ∀ u h, fderiv ℝ F u h = nativeScale*(Q h u+Q u h+2*read3 T u u h))
    (u h k : E) :
    fderiv ℝ (fderiv ℝ F) u h k = nativeScale*(Q h k+Q k h+4*read3 T u h k) := by
  let ev : E → ℝ := fun v => fderiv ℝ F v k
  have hv : DifferentiableAt ℝ (fderiv ℝ F) u := hSecond u
  have heval : DifferentiableAt ℝ ev u := hv.clm_apply (differentiableAt_const k)
  have hread : fderiv ℝ ev u h = fderiv ℝ (fderiv ℝ F) u h k := by
    unfold ev
    rw [fderiv_clm_apply hv (differentiableAt_const k)]
    simp
  let c0 := nativeScale*(Q k u+Q u k+2*read3 T u u k)
  let c1 := nativeScale*(Q h k+Q k h+4*read3 T u h k)
  let c2 := nativeScale*(2*read3 T h h k)
  have He : (fun t : ℝ => ev (u+t•h)) = fun t => c0+t*c1+t^2*c2+t^3*0 := by
    funext t
    change fderiv ℝ F (u+t•h) k = _
    rw [hFirst,read3TwoLine T hs]
    have q := qTwoSidesLine Q u h k t
    dsimp only [c0,c1,c2]
    rw [show Q k (u+t•h)+Q (u+t•h) k = _ from q]
    ring
  have HA := readActualFDerivOnLine heval.hasFDerivAt h
  rw [He] at HA
  exact hread.symm.trans (HA.unique (derivAtZeroCubic c0 c1 c2 0))

private theorem normalizedZeroEvaluation
    (Q : E →L[ℝ] E →L[ℝ] ℝ) (T : CubicForm E) (h : E) :
    nativeScale * (Q h 0 + Q 0 h + 2 * read3 T 0 0 h) = 0 := by
  have hL : Q h (0 : E) = 0 := (Q h).map_zero
  have hi : Q (0 : E) = (0 : E →L[ℝ] ℝ) := Q.map_zero
  have hR : Q (0 : E) h = 0 := by
    simpa only [ContinuousLinearMap.zero_apply] using
      congrArg (fun L : E →L[ℝ] ℝ => L h) hi
  rw [hL,hR,vzero0]
  ring

end NativePolynomial

theorem originalTargetUnperturbedCSVariations :
    ExpectedUnperturbedNativeB2870 := by
  intro s
  obtain ⟨C,Q,T,hcs,hC,hL4,hSym,_hDiag,hForm,_hRem,_hBound,hCont,hDer⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons.the_same_original_target_has_its_unconditional_native_chern_simons_realization s
  let U := s.BanachSpace
  let K := s.x.representative
  let A := targetReference s.x
  let hn : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
  let F := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
  have hSmooth2 : Differentiable ℝ (fderiv ℝ F) :=
    (hCont.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hD (u h : U) : fderiv ℝ F u h =
      -(1 / (4 * Real.pi ^ 2)) * (Q h u + Q u h + 2 * T ![u,u,h]) := by
    exact actualNormalizedCSFirst Q T F hSym hForm hDer u h
  have hD2 (u h k : U) : fderiv ℝ (fderiv ℝ F) u h k =
      -(1 / (4 * Real.pi ^ 2)) * (Q h k + Q k h + 4 * T ![u,h,k]) := by
    exact actualNormalizedCSSecond Q T F hSym hSmooth2 hD u h k
  have hD0 : fderiv ℝ F 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro h
    change fderiv ℝ F 0 h = (0 : ℝ)
    rw [hD]
    exact normalizedZeroEvaluation Q T h
  have h0 : HasFDerivAt F (0 : U →L[ℝ] ℝ) 0 := by
    rw [← hD0]
    exact hDer (0 : U)
  exact ⟨C,Q,T,hcs,hC,hL4,hSym,hForm,
    (fun u => ⟨hDer u,(hSmooth2 u).hasFDerivAt⟩),hD,hD2,h0⟩

def IndependentUnperturbedNativeB2870 : Prop :=
  ∀ s : TargetSetup,
    let K := s.x.representative
    let A := targetReference s.x
    let U := BanachConfiguration K s.degree s.exponent s.degree_ne_zero A s.order
    let hν : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
    ∃ C : ℝ, ∃ Q : U →L[ℝ] U →L[ℝ] ℝ, ∃ T : CubicForm U,
      ∃ hcs : ChernSimonsRealizationGoal K s.degree s.exponent s.degree_ne_zero A s.order,
        let f := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hcs
        0 ≤ C ∧ NativePhysicalL4At s C ∧ OriginalTargetChernSimonsHasItsActualBanachCubic.Symmetric U T ∧
        (∀ u : U, f u = (-(1 / (4 * Real.pi ^ 2))) * (Q u u + (2 / 3 : ℝ) * T ![u, u, u])) ∧
        (∀ u : U, HasFDerivAt f (fderiv ℝ f u) u ∧
          HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) u) u) ∧
        (∀ u h : U, fderiv ℝ f u h =
          (-(1 / (4 * Real.pi ^ 2))) * (Q h u + Q u h + 2 * T ![u, u, h])) ∧
        (∀ u h k : U, fderiv ℝ (fderiv ℝ f) u h k =
          (-(1 / (4 * Real.pi ^ 2))) * (Q h k + Q k h + 4 * T ![u, h, k])) ∧
        HasFDerivAt f (0 : U →L[ℝ] ℝ) 0

example : ExpectedUnperturbedNativeB2870 = IndependentUnperturbedNativeB2870 := rfl
example : IndependentUnperturbedNativeB2870 := originalTargetUnperturbedCSVariations

end KnotHolonomy.ProofExecution20261113.B2870SameNativeUnperturbedCSVariations

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.B2870SameNativeUnperturbedCSVariations.originalTargetUnperturbedCSVariations
  let rows : Array (Name × Name × Nat × String) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons.the_same_original_target_has_its_unconditional_native_chern_simons_realization,`KnotHolonomy.ProofExecution20261113.OriginalTargetHasItsUnconditionalNativeChernSimons,1,"B2867_same_actual_unassumed_Q_T_hcs")]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let uses ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 768 do
    let stack ← pending.get
    if stack.isEmpty then break
    let n := stack.back!
    pending.set stack.pop
    let some decl := env.find? n | throwError "B2870_STAGE_A_MISSING_DECLARATION {n}"
    let some proof := decl.value? (allowOpaque := true) | continue
    let visit : BaseIO Unit := proof.forEach fun x => do
      if let .const c _ := x then
        if (env.getModuleIdxFor? c).isNone && !(← seen.get).contains c then
          seen.modify (·.push c)
          pending.modify (·.push c)
      if x.isApp then
        if let .const c _ := x.getAppFn then
          if rows.any (fun t => t.1 == c) then
            uses.modify (·.push (c,n,x.getAppNumArgs'))
    liftM visit
  unless (← pending.get).isEmpty do throwError "B2870_STAGE_A_REACHABILITY_LIMIT"
  for (c,home,k,label) in rows do
    let mh := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i]!)
    unless mh == some home do throwError "B2870_STAGE_A_PARENT_MODULE_MISMATCH {label} got {mh}"
    let us := (← uses.get).filter (fun t => t.1 == c)
    let ar := us.foldl (fun m x => max m x.2.2) 0
    unless ar == k do throwError "B2870_STAGE_A_ACTUAL_PARENT_MISSING {label} expected {k} actual {ar}"
    logInfo m!"B2870_NATIVE_STAGE_A_ACTUAL_PARENT {label} argCount={ar} through={(us.filter (fun z => z.2.2 == ar)).toList}"
  let ax ← Lean.collectAxioms root
  unless ax.size == 3 && ax.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "B2870_STAGE_A_WRONG_AXIOMS {root} {ax}"
  logInfo m!"B2870_NATIVE_STAGE_A_ACTUAL_STD3 {root} {ax}"
