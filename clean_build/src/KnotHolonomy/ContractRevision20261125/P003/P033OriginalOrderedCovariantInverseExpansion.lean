import KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryCompact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence

open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryExpansion
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedOrdinaryCompact

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantInverseExpansion

universe u v w
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
private abbrev X := NativeE 4
private abbrev Y := NativeE 3
private abbrev EndY := Y →L[ℝ] Y

private abbrev basisVec (j : Fin 4) : X := EuclideanSpace.basisFun (Fin 4) ℝ j

structure OriginalOrderedCovariantInverseTerm (q : ℕ) where
  order : ℕ
  slots : Fin q → Fin 4
  derivativeSlots : Fin order → Fin 4
  coefficient : NativeE 4 → (NativeE 3 →L[ℝ] NativeE 3)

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

private abbrev slot (f : X → Y) (n : ℕ) (j : Fin n → Fin 4) : X → Y :=
  fun x => iteratedFDeriv ℝ n f x (reverseBasisTuple 4 n j)

private theorem local_iterated_diff {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {x : X} (hx : x ∈ U) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x := by
  have hwithin : DifferentiableAt ℝ (iteratedFDerivWithin ℝ n f U) x :=
    ((hf.differentiableOn_iteratedFDerivWithin (m := n)
      (by exact_mod_cast (ENat.coe_lt_top n)) hU.uniqueDiffOn) x hx).differentiableAt
        (hU.mem_nhds hx)
  have hgerm : iteratedFDerivWithin ℝ n f U =ᶠ[𝓝 x] iteratedFDeriv ℝ n f :=
    Filter.mem_of_superset (hU.mem_nhds hx)
      (fun y hy => iteratedFDerivWithin_of_isOpen n hU hy)
  exact hwithin.congr_of_eventuallyEq hgerm.symm

private theorem local_slot_step {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) (j : Fin n → Fin 4) (b : Fin 4)
    {x : X} (hx : x ∈ U) :
    fderiv ℝ (slot f n j) x (basisVec b) = slot f (n+1) (Fin.snoc j b) x := by
  unfold slot
  rw [fderiv_orderedEvaluation _ x _ (local_iterated_diff hU hf n hx),
    reverseBasisTuple_snoc, iteratedFDeriv_succ_apply_left] <;> rfl

private theorem word_smooth {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (js : List (Fin 4)) :
    ContDiffOn ℝ ∞ (originalOuterBasisWordDerivative js f) U := by
  induction js with
  | nil => exact hf
  | cons j js ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem local_slot_diff {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) (j : Fin n → Fin 4) {x : X} (hx : x ∈ U) :
    DifferentiableAt ℝ (slot f n j) x := by
  have he : originalOuterBasisWordDerivative (List.ofFn j).reverse f =ᶠ[𝓝 x] slot f n j :=
    Filter.mem_of_superset (hU.mem_nhds hx)
      (fun y hy => originalOuterBasisWordDerivative_eq_iteratedReverseBasis f U hU hf n j y hy)
  exact (((word_smooth hU hf (List.ofFn j).reverse).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)).congr_of_eventuallyEq he.symm

private theorem clm_list_sum {ι : Type v} (A : EndY) (ts : List ι) (f : ι → Y) :
    A ((ts.map f).sum) = (ts.map fun t => A (f t)).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih => simp only [List.map_cons,List.sum_cons,map_add,ih]

theorem originalOrderedCovariantBasisCoefficient_inverseOrdinaryExpansion
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (i : (originalNativeAtlas S).Chart)
    (q : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (n : ℕ) (a : Fin (q+n) → Fin 4) :
    let U := (originalNativeAtlas S).domain i
    ∃ ts : List (OriginalOrderedCovariantInverseTerm q),
      (∀ t ∈ ts, t.order ≤ n ∧ ContDiffOn ℝ ∞ t.coefficient U) ∧
      ∀ (s : NativeCompactCore.Core (originalNativeAtlas S)
          (fun b => NativeOrdered 4 q (OriginalNativeColour S b)) Rq.toNativeLinearTransport)
        (x : NativeE 4), x ∈ U →
        originalOrderedCovariantBasisCoefficient S hS i q Rq s n a x =
          (ts.map (fun t => t.coefficient x
            (iteratedFDeriv ℝ t.order
              (originalOrderedCovariantBasisCoefficient S hS i q Rq s 0 t.slots) x
              (reverseBasisTuple 4 t.order t.derivativeSlots)))).sum := by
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
  let E (s : Src) (t : OriginalOrderedCovariantInverseTerm q) : X → Y :=
    slot (G s 0 t.slots) t.order t.derivativeSlots
  let Eval (s : Src) (t : OriginalOrderedCovariantInverseTerm q) (x : X) : Y :=
    t.coefficient x (E s t x)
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
  let post (A : X → EndY) (t : OriginalOrderedCovariantInverseTerm q) :
      OriginalOrderedCovariantInverseTerm q :=
    ⟨t.order,t.slots,t.derivativeSlots,fun x => (A x).comp (t.coefficient x)⟩
  let negGam (j k t : Fin 4) (x : X) : EndY :=
    -(gamma j k t x • ContinuousLinearMap.id ℝ Y)
  have hNeg (j k t : Fin 4) : ContDiffOn ℝ ∞ (negGam j k t) U :=
    ((hGamma j k t).smul contDiffOn_const).neg
  let step (j : Fin 4) (t : OriginalOrderedCovariantInverseTerm q) :
      List (OriginalOrderedCovariantInverseTerm q) :=
    [⟨t.order,t.slots,t.derivativeSlots,fun x => fderiv ℝ t.coefficient x (e j)⟩,
     ⟨t.order+1,t.slots,Fin.snoc t.derivativeSlots j,t.coefficient⟩]
  have hStepGood (j : Fin 4) (t : OriginalOrderedCovariantInverseTerm q)
      (hB : ContDiffOn ℝ ∞ t.coefficient U) (r : OriginalOrderedCovariantInverseTerm q)
      (hr : r ∈ step j t) :
      r.order ≤ t.order+1 ∧ ContDiffOn ℝ ∞ r.coefficient U := by
    simp only [step,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr
    · subst r
      exact ⟨Nat.le_succ _, (hB.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩
    · subst r
      exact ⟨le_rfl,hB⟩
  have hStepEval (s : Src) (j : Fin 4) (t : OriginalOrderedCovariantInverseTerm q)
      (hB : ContDiffOn ℝ ∞ t.coefficient U) (x : X) (hx : x ∈ U) :
      fderiv ℝ (Eval s t) x (e j) = ((step j t).map (fun r => Eval s r x)).sum := by
    have hBd : DifferentiableAt ℝ t.coefficient x :=
      (hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hEd : DifferentiableAt ℝ (E s t) x :=
      local_slot_diff hU (hG s 0 t.slots) t.order t.derivativeSlots hx
    have hD : fderiv ℝ (Eval s t) x (e j) =
        (fderiv ℝ t.coefficient x (e j)) (E s t x) +
          t.coefficient x (fderiv ℝ (E s t) x (e j)) :=
      deriv_apply t.coefficient (E s t) x (e j) hBd hEd
    have hT : fderiv ℝ (E s t) x (e j) =
        slot (G s 0 t.slots) (t.order+1) (Fin.snoc t.derivativeSlots j) x :=
      local_slot_step hU (hG s 0 t.slots) t.order t.derivativeSlots j hx
    rw [hD,hT]
    simp only [step,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Eval,E]
  have hPost (s : Src) (A : X → EndY) (ts : List (OriginalOrderedCovariantInverseTerm q)) (x : X) :
      ((ts.map (post A)).map (fun r => Eval s r x)).sum =
        (A x) ((ts.map (fun t => Eval s t x)).sum) := by
    rw [clm_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rfl
  induction n with
  | zero =>
    let t : OriginalOrderedCovariantInverseTerm q :=
      ⟨0,a,Fin.elim0,fun _ => ContinuousLinearMap.id ℝ Y⟩
    refine ⟨[t],?_,?_⟩
    · intro r hr
      have he : r = t := List.mem_singleton.mp hr
      subst r
      exact ⟨le_rfl,contDiffOn_const⟩
    · intro s x hx
      change G s 0 a x = ([t].map fun r => Eval s r x).sum
      simp [t,Eval,E,slot,iteratedFDeriv_zero_apply]
  | succ n ih =>
    let j : Fin 4 := a 0
    let a₀ : Fin (q+n) → Fin 4 := Fin.tail a
    have hcons : (Fin.cons j a₀ : Fin ((q+n)+1) → Fin 4) = a := by
      funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · simp only [Fin.cons_zero,j]
      · simp only [Fin.cons_succ,a₀,Fin.tail]
    obtain ⟨ts,hAll,hRep⟩ := ih a₀
    choose tup hUpdAll hUpdRep using
      fun (k : Fin (q+n)) (t : Fin 4) => ih (Function.update a₀ k t)
    let dts := ts.flatMap (step j)
    let cts := ts.map (post (colour j))
    let oneGam (k : Fin (q+n)) (t : Fin 4) := (tup k t).map (post (negGam j (a₀ k) t))
    let gts := (List.ofFn fun k : Fin (q+n) => k).flatMap
      (fun k => (List.ofFn fun t : Fin 4 => t).flatMap (oneGam k))
    refine ⟨dts ++ cts ++ gts,?_,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hdc | hg
      · rcases List.mem_append.mp hdc with hd | hc
        · obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hd
          obtain ⟨ho,hsm⟩ := hStepGood j t (hAll t ht).2 r hr
          exact ⟨ho.trans (Nat.succ_le_succ (hAll t ht).1),hsm⟩
        · obtain ⟨t,ht,hr⟩ := List.mem_map.mp hc
          subst r
          exact ⟨(hAll t ht).1.trans (Nat.le_succ _),
            (hCol j).clm_comp (hAll t ht).2⟩
      · obtain ⟨k,_,hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨l,_,hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨t,ht,hr⟩ := List.mem_map.mp hg
        subst r
        exact ⟨(hUpdAll k l t ht).1.trans (Nat.le_succ _),
          (hNeg j (a₀ k) l).clm_comp (hUpdAll k l t ht).2⟩
    · intro s x hx
      have hp (y : X) (hy : y ∈ U) :
          G s n a₀ y = (ts.map fun t => Eval s t y).sum := hRep s y hy
      have he : G s n a₀ =ᶠ[𝓝 x] (fun y => (ts.map fun t => Eval s t y).sum) :=
        Filter.mem_of_superset (hU.mem_nhds hx) hp
      have hDiff (t : OriginalOrderedCovariantInverseTerm q) (ht : t ∈ ts) :
          DifferentiableAt ℝ (Eval s t) x :=
        by
          have hB : DifferentiableAt ℝ t.coefficient x :=
            ((hAll t ht).2.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
          have hE : DifferentiableAt ℝ (E s t) x :=
            local_slot_diff hU (hG s 0 t.slots) t.order t.derivativeSlots hx
          exact (hB.hasFDerivAt.clm_apply hE.hasFDerivAt).differentiableAt
      have hDE : fderiv ℝ (G s n a₀) x (e j) = (dts.map fun t => Eval s t x).sum := by
        calc
          _ = fderiv ℝ (fun y => (ts.map fun t => Eval s t y).sum) x (e j) :=
            congrArg (fun D : X →L[ℝ] Y => D (e j)) he.fderiv_eq
          _ = (ts.map fun t => fderiv ℝ (Eval s t) x (e j)).sum :=
            deriv_list ts (Eval s) x (e j) hDiff
          _ = (ts.map fun t => ((step j t).map fun r => Eval s r x).sum).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro t ht
            exact hStepEval s j t (hAll t ht).2 x hx
          _ = _ := (flatSum ts (step j) (fun t => Eval s t x)).symm
      have hCE : colour j x (G s n a₀ x) = (cts.map fun t => Eval s t x).sum := by
        rw [hp x hx]
        exact (hPost s (colour j) ts x).symm
      have hGE : (gts.map fun t => Eval s t x).sum =
          -(∑ k : Fin (q+n), ∑ t : Fin 4, gamma j (a₀ k) t x • G s n (Function.update a₀ k t) x) := by
        calc
          _ = ∑ k : Fin (q+n), ∑ t : Fin 4, ((oneGam k t).map fun r => Eval s r x).sum := by
            simp only [gts,flatSum,List.map_ofFn,sumOfFn,Function.comp_apply] <;> rfl
          _ = ∑ k : Fin (q+n), ∑ t : Fin 4, -(gamma j (a₀ k) t x • G s n (Function.update a₀ k t) x) := by
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro t ht
            have hlocal : G s n (Function.update a₀ k t) x =
                ((tup k t).map fun r => Eval s r x).sum :=
              hUpdRep k t s x hx
            simpa only [oneGam,negGam,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, ← hlocal] using hPost s (negGam j (a₀ k) t) (tup k t) x
          _ = _ := by simp only [Finset.sum_neg_distrib]
      change G s (n+1) a x = (((dts ++ cts) ++ gts).map fun t => Eval s t x).sum
      rw [← hcons,List.map_append,List.map_append,List.sum_append,List.sum_append,
        ← hDE,← hCE,hGE,dG s n a₀ j x hx]
      abel


end KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantInverseExpansion

#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantInverseExpansion.OriginalOrderedCovariantInverseTerm
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantInverseExpansion.OriginalOrderedCovariantInverseTerm
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantInverseExpansion.originalOrderedCovariantBasisCoefficient_inverseOrdinaryExpansion
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantInverseExpansion.originalOrderedCovariantBasisCoefficient_inverseOrdinaryExpansion
