import KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion
universe u v w
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
private abbrev X := NativeE 4
private abbrev Y := NativeE 3
private abbrev EndY := Y →L[ℝ] Y

structure OriginalOrderedOrdinaryExpansionTerm (q : ℕ) where
  order : ℕ
  slots : Fin (q+order) → Fin 4
  coefficient : NativeE 4 → NativeE 3 →L[ℝ] NativeE 3

def originalOuterBasisWordDerivative :
    List (Fin 4) → (NativeE 4 → NativeE 3) → NativeE 4 → NativeE 3
  | [], f => f
  | j :: js, f => fun x =>
      fderiv ℝ (originalOuterBasisWordDerivative js f) x
        (EuclideanSpace.basisFun (Fin 4) ℝ j)

private theorem flatSum {ι : Type v} {κ : Type w} (s : List ι) (p : ι → List κ) (f : κ → Y) :
    ((s.flatMap p).map f).sum = (s.map fun i => ((p i).map f).sum).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.map_append, List.sum_append, ih]

private theorem sumOfFn {n : ℕ} (f : Fin n → Y) :
    (List.ofFn f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem hasFDeriv_list {ι : Type v} (ts : List ι) (p : ι → X → Y) (x : X)
    (h : ∀ t ∈ ts, DifferentiableAt ℝ (p t) x) :
    HasFDerivAt (fun y => (ts.map fun t => p t y).sum)
      (ts.map fun t => fderiv ℝ (p t) x).sum x := by
  induction ts with
  | nil => simpa using (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (0:Y)))
  | cons a ts ih =>
    have ha := (h a (List.mem_cons_self ..)).hasFDerivAt
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ha.add ht

private theorem deriv_list {ι : Type v} (ts : List ι) (p : ι → X → Y) (x e : X)
    (h : ∀ t ∈ ts, DifferentiableAt ℝ (p t) x) :
    fderiv ℝ (fun y => (ts.map fun t => p t y).sum) x e =
      (ts.map fun t => fderiv ℝ (p t) x e).sum := by
  rw [(hasFDeriv_list ts p x h).fderiv]
  clear h
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [ih]

private theorem deriv_apply (B : X → EndY) (G : X → Y) (x e : X)
    (hB : DifferentiableAt ℝ B x) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun y => B y (G y)) x e =
      (fderiv ℝ B x e) (G x) + B x (fderiv ℝ G x e) := by
  rw [(hB.hasFDerivAt.clm_apply hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  exact add_comm _ _

theorem originalOrderedCovariantBasisCoefficient_ordinaryExpansion
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (i : (originalNativeAtlas S).Chart)
    (q : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (n : ℕ) (a : Fin (q+n) → Fin 4) (js : List (Fin 4)) :
    let U := (originalNativeAtlas S).domain i
    ∃ ts : List (OriginalOrderedOrdinaryExpansionTerm q),
      (∀ t ∈ ts, t.order ≤ n + js.length ∧ ContDiffOn ℝ ∞ t.coefficient U) ∧
      ∀ (s : NativeCompactCore.Core (originalNativeAtlas S)
          (fun b => NativeOrdered 4 q (OriginalNativeColour S b)) Rq.toNativeLinearTransport)
        (x : NativeE 4) (hx : x ∈ U),
        originalOuterBasisWordDerivative js
            (originalOrderedCovariantBasisCoefficient S hS i q Rq s n a) x =
          (ts.map (fun t => t.coefficient x
            (originalOrderedCovariantBasisCoefficient S hS i q Rq s t.order t.slots x))).sum := by
  classical
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  intro U
  let V := OriginalNativeColour S i
  let Src := NativeCompactCore.Core (originalNativeAtlas S)
    (fun b => NativeOrdered 4 q (OriginalNativeColour S b)) Rq.toNativeLinearTransport
  let C := originalNativeConnection S hS
  let c := Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) i
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let left := c.toContinuousLinearEquiv.toContinuousLinearMap
  let right := c.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let colour (j : Fin 4) (x : X) : EndY := left.comp ((C.coefficient i x (e j)).comp right)
  let coord (t : Fin 4) : X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.toBasis.coord t)
  let gamma (j k t : Fin 4) (x : X) : ℝ := coord t (C.christoffel i x (e j) (e k))
  let G (s : Src) (r : ℕ) (b : Fin (q+r) → Fin 4) : X → Y :=
    originalOrderedCovariantBasisCoefficient S hS i q Rq s r b
  let Eval (s : Src) (b : OriginalOrderedOrdinaryExpansionTerm q) (x : X) : Y :=
    b.coefficient x (G s b.order b.slots x)
  have hU : IsOpen U := (originalNativeAtlas S).domain_open i
  have hCol (j : Fin 4) : ContDiffOn ℝ ∞ (colour j) U :=
    contDiffOn_const.clm_comp
      (((originalNativeConnection_colour_smooth S hS i).clm_apply contDiffOn_const).clm_comp contDiffOn_const)
  have hGamma (j k t : Fin 4) : ContDiffOn ℝ ∞ (gamma j k t) U := by
    have h := ((originalNativeConnection_tangent_smooth S hS i).clm_apply
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : X => e j) U)).clm_apply
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : X => e k) U)
    exact ((coord t).contDiff (n := ∞)).comp_contDiffOn h
  have hG (s : Src) (r : ℕ) (b : Fin (q+r) → Fin 4) : ContDiffOn ℝ ∞ (G s r b) U := by
    let T : X → NativeOrdered 4 (q+r) V := orderedCovariantTensorJet C s r i
    have hT : ContDiffOn ℝ ∞ T U :=
      orderedCovariantTensorJet_smooth C s (originalNativeConnection_colour_smooth S hS)
        (originalNativeConnection_tangent_smooth S hS) r i
    exact (left.contDiff (n := ∞)).comp_contDiffOn
      (orderedEvaluation_smooth T U hT (fun j => e (b j)))
  have dG (s : Src) (r : ℕ) (b : Fin (q+r) → Fin 4) (j : Fin 4) (x : X) (hx : x ∈ U) :
      fderiv ℝ (G s r b) x (e j) =
        G s (r+1) (Fin.cons j b) x - colour j x (G s r b x) +
        ∑ k : Fin (q+r), ∑ t : Fin 4, gamma j (b k) t x • G s r (Function.update b k t) x :=
    originalOrderedCovariantBasisCoefficient_direction S hS i q Rq s r b j x hx
  let tangent (j : Fin 4) (b : OriginalOrderedOrdinaryExpansionTerm q)
      (k : Fin (q+b.order)) (t : Fin 4) : OriginalOrderedOrdinaryExpansionTerm q :=
    ⟨b.order,Function.update b.slots k t,fun x => gamma j (b.slots k) t x • b.coefficient x⟩
  let step (j : Fin 4) (b : OriginalOrderedOrdinaryExpansionTerm q) :
      List (OriginalOrderedOrdinaryExpansionTerm q) :=
    [⟨b.order,b.slots,fun x => fderiv ℝ b.coefficient x (e j)⟩,
     ⟨b.order+1,Fin.cons j b.slots,b.coefficient⟩,
     ⟨b.order,b.slots,fun x => -(b.coefficient x).comp (colour j x)⟩] ++
    (List.ofFn fun k : Fin (q+b.order) => k).flatMap
      (fun k => List.ofFn fun t : Fin 4 => tangent j b k t)
  have hStepGood (j : Fin 4) (b : OriginalOrderedOrdinaryExpansionTerm q)
      (hB : ContDiffOn ℝ ∞ b.coefficient U) (r : OriginalOrderedOrdinaryExpansionTerm q)
      (hr : r ∈ step j b) :
      r.order ≤ b.order+1 ∧ ContDiffOn ℝ ∞ r.coefficient U := by
    rcases List.mem_append.mp hr with hl | ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with hl | hl | hl
      · subst r
        exact ⟨Nat.le_succ _, (hB.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩
      · subst r
        exact ⟨le_rfl,hB⟩
      · subst r
        exact ⟨Nat.le_succ _, (hB.clm_comp (hCol j)).neg⟩
    · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp ht
      obtain ⟨t,ht⟩ := List.mem_ofFn.mp hk
      subst r
      exact ⟨Nat.le_succ _, (hGamma j (b.slots k) t).smul hB⟩
  have hStepEval (s : Src) (j : Fin 4) (b : OriginalOrderedOrdinaryExpansionTerm q)
      (hB : ContDiffOn ℝ ∞ b.coefficient U) (x : X) (hx : x ∈ U) :
      fderiv ℝ (Eval s b) x (e j) = ((step j b).map (fun t => Eval s t x)).sum := by
    have hBd : DifferentiableAt ℝ b.coefficient x :=
      (hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hGd : DifferentiableAt ℝ (G s b.order b.slots) x :=
      ((hG s b.order b.slots).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hD : fderiv ℝ (Eval s b) x (e j) =
        (fderiv ℝ b.coefficient x (e j)) (G s b.order b.slots x) +
          b.coefficient x (fderiv ℝ (G s b.order b.slots) x (e j)) :=
      deriv_apply b.coefficient (G s b.order b.slots) x (e j) hBd hGd
    rw [hD, dG s b.order b.slots j x hx]
    simp only [step,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,flatSum,List.map_ofFn,sumOfFn,Function.comp_apply,Eval,tangent,
      ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      map_add,map_sub,map_sum,map_smul]
    abel
  induction js with
  | nil =>
    let t : OriginalOrderedOrdinaryExpansionTerm q := ⟨n,a,fun _ => ContinuousLinearMap.id ℝ Y⟩
    refine ⟨[t],?_,?_⟩
    · intro r hr
      have he : r = t := List.mem_singleton.mp hr
      subst r
      exact ⟨Nat.le_refl _,contDiffOn_const⟩
    · intro s x hx
      change G s n a x = ([t].map fun t => Eval s t x).sum
      simp [t, Eval]
  | cons j js ih =>
    obtain ⟨ts,hAll,hPrev⟩ := ih
    refine ⟨ts.flatMap (step j),?_,?_⟩
    · intro r hr
      obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨hn,hs⟩ := hAll b hb
      obtain ⟨hr',hsm⟩ := hStepGood j b hs r hr
      exact ⟨hr'.trans (Nat.add_le_add_right hn 1),hsm⟩
    · intro s x hx
      change fderiv ℝ (originalOuterBasisWordDerivative js (G s n a)) x (e j) =
        ((ts.flatMap (step j)).map fun t => Eval s t x).sum
      have hEq : originalOuterBasisWordDerivative js (G s n a) =ᶠ[𝓝 x]
          (fun y => (ts.map fun t => Eval s t y).sum) :=
        Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hPrev s y hy)
      have hDiff (b : OriginalOrderedOrdinaryExpansionTerm q) (hb : b ∈ ts) :
          DifferentiableAt ℝ (Eval s b) x :=
        ((((hAll b hb).2.clm_apply (hG s b.order b.slots)).contDiffAt
          (hU.mem_nhds hx)).differentiableAt (by simp))
      calc
        _ = fderiv ℝ (fun y => (ts.map fun t => Eval s t y).sum) x (e j) :=
          congrArg (fun T : X →L[ℝ] Y => T (e j)) hEq.fderiv_eq
        _ = (ts.map fun t => fderiv ℝ (Eval s t) x (e j)).sum :=
          deriv_list ts (Eval s) x (e j) hDiff
        _ = (ts.map fun t => ((step j t).map fun b => Eval s b x).sum).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro b hb
          exact hStepEval s j b (hAll b hb).2 x hx
        _ = _ := (flatSum ts (step j) (fun t => Eval s t x)).symm

end KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion

#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion.OriginalOrderedOrdinaryExpansionTerm
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion.OriginalOrderedOrdinaryExpansionTerm
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion.originalOrderedCovariantBasisCoefficient_ordinaryExpansion
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion.originalOrderedCovariantBasisCoefficient_ordinaryExpansion
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion.originalOuterBasisWordDerivative
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion.originalOuterBasisWordDerivative
