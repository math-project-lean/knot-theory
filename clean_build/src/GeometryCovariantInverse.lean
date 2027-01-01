import GeometryCovariantCompact
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 P038.CovariantExpansion P038.CovariantCompact
namespace P038.CovariantInverse
universe u v w
variable {D : ℕ}
private abbrev Y := NativeE 3
private abbrev EndY := Y →L[ℝ] Y

private abbrev basisVec (j : Fin D) : (NativeE D) := EuclideanSpace.basisFun (Fin D) ℝ j

structure InverseTerm (D q : ℕ) where
  order : ℕ
  slots : Fin q → Fin D
  derivativeSlots : Fin order → Fin D
  coefficient : NativeE D → (NativeE 3 →L[ℝ] NativeE 3)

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

private theorem hasFDeriv_list {ι : Type v} (ts : List ι) (p : ι → (NativeE D) → Y) (x : (NativeE D))
    (h : ∀ t ∈ ts, DifferentiableAt ℝ (p t) x) :
    HasFDerivAt (fun y => (ts.map fun t => p t y).sum)
      (ts.map fun t => fderiv ℝ (p t) x).sum x := by
  induction ts with
  | nil => simpa using (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (0:Y)))
  | cons a ts ih =>
    have ha := (h a (List.mem_cons_self ..)).hasFDerivAt
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ha.add ht

private theorem deriv_list {ι : Type v} (ts : List ι) (p : ι → (NativeE D) → Y) (x e : (NativeE D))
    (h : ∀ t ∈ ts, DifferentiableAt ℝ (p t) x) :
    fderiv ℝ (fun y => (ts.map fun t => p t y).sum) x e =
      (ts.map fun t => fderiv ℝ (p t) x e).sum := by
  rw [(hasFDeriv_list ts p x h).fderiv]
  clear h
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [ih]

private theorem deriv_apply (B : (NativeE D) → EndY) (G : (NativeE D) → Y) (x e : (NativeE D))
    (hB : DifferentiableAt ℝ B x) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun y => B y (G y)) x e =
      (fderiv ℝ B x e) (G x) + B x (fderiv ℝ G x e) := by
  rw [(hB.hasFDerivAt.clm_apply hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  exact add_comm _ _

private abbrev slot (f : (NativeE D) → Y) (n : ℕ) (j : Fin n → Fin D) : (NativeE D) → Y :=
  fun x => iteratedFDeriv ℝ n f x (reverseBasisTuple D n j)

private theorem local_iterated_diff {f : (NativeE D) → Y} {U : Set (NativeE D)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {x : (NativeE D)} (hx : x ∈ U) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x := by
  have hwithin : DifferentiableAt ℝ (iteratedFDerivWithin ℝ n f U) x :=
    ((hf.differentiableOn_iteratedFDerivWithin (m := n)
      (by exact_mod_cast (ENat.coe_lt_top n)) hU.uniqueDiffOn) x hx).differentiableAt
        (hU.mem_nhds hx)
  have hgerm : iteratedFDerivWithin ℝ n f U =ᶠ[𝓝 x] iteratedFDeriv ℝ n f :=
    Filter.mem_of_superset (hU.mem_nhds hx)
      (fun y hy => iteratedFDerivWithin_of_isOpen n hU hy)
  exact hwithin.congr_of_eventuallyEq hgerm.symm

private theorem local_slot_step {f : (NativeE D) → Y} {U : Set (NativeE D)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) (j : Fin n → Fin D) (b : Fin D)
    {x : (NativeE D)} (hx : x ∈ U) :
    fderiv ℝ (slot f n j) x (basisVec b) = slot f (n+1) (Fin.snoc j b) x := by
  unfold slot
  rw [fderiv_orderedEvaluation _ x _ (local_iterated_diff hU hf n hx),
    reverseBasisTuple_snoc, iteratedFDeriv_succ_apply_left] <;> rfl

private theorem word_smooth {f : (NativeE D) → Y} {U : Set (NativeE D)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (js : List (Fin D)) :
    ContDiffOn ℝ ∞ (outerDerivative js f) U := by
  induction js with
  | nil => exact hf
  | cons j js ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem local_slot_diff {f : (NativeE D) → Y} {U : Set (NativeE D)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) (j : Fin n → Fin D) {x : (NativeE D)} (hx : x ∈ U) :
    DifferentiableAt ℝ (slot f n j) x := by
  have he : outerDerivative (List.ofFn j).reverse f =ᶠ[𝓝 x] slot f n j :=
    Filter.mem_of_superset (hU.mem_nhds hx)
      (fun y hy => outerDerivative_eq_iteratedReverseBasis f U hU hf n j y hy)
  exact (((word_smooth hU hf (List.ofFn j).reverse).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)).congr_of_eventuallyEq he.symm

private theorem clm_list_sum {ι : Type v} (A : EndY) (ts : List ι) (f : ι → Y) :
    A ((ts.map f).sum) = (ts.map fun t => A (f t)).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih => simp only [List.map_cons,List.sum_cons,map_add,ih]

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

include hC hΓ in
theorem inverseExpansion
    (i : (A).Chart)
    (q : ℕ)
    (Rq : NativeOrderedTensorData (A) (V)
      (B) q)
    (n : ℕ) (a : Fin (q+n) → Fin A.dimension) :
    let U := (A).domain i
    ∃ ts : List (InverseTerm A.dimension q),
      (∀ t ∈ ts, t.order ≤ n ∧ ContDiffOn ℝ ∞ t.coefficient U) ∧
      ∀ (s : NativeCompactCore.Core (A)
          (fun b => NativeOrdered A.dimension q (V b)) Rq.toNativeLinearTransport)
        (x : A.Model), x ∈ U →
        nativeBasis B C i q Rq s n a x =
          (ts.map (fun t => t.coefficient x
            (iteratedFDeriv ℝ t.order
              (nativeBasis B C i q Rq s 0 t.slots) x
              (reverseBasisTuple A.dimension t.order t.derivativeSlots)))).sum := by
  classical
  intro U
  let Fibre := V i
  let Src := NativeCompactCore.Core (A)
    (fun b => NativeOrdered A.dimension q (V b)) Rq.toNativeLinearTransport
  let c := Geometry.GG37.nativeColour (A) (V)
    (B) i
  let e := EuclideanSpace.basisFun (Fin A.dimension) ℝ
  let left := c.toContinuousLinearEquiv.toContinuousLinearMap
  let right := c.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let colour (j : Fin A.dimension) (x : A.Model) : EndY := left.comp ((C.coefficient i x (e j)).comp right)
  let coord (t : Fin A.dimension) : A.Model →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.toBasis.coord t)
  let gamma (j k t : Fin A.dimension) (x : A.Model) : ℝ := coord t (C.christoffel i x (e j) (e k))
  let G (s : Src) (r : ℕ) (b : Fin (q+r) → Fin A.dimension) : A.Model → Y :=
    nativeBasis B C i q Rq s r b
  let E (s : Src) (t : InverseTerm A.dimension q) : A.Model → Y :=
    slot (G s 0 t.slots) t.order t.derivativeSlots
  let Eval (s : Src) (t : InverseTerm A.dimension q) (x : A.Model) : Y :=
    t.coefficient x (E s t x)
  have hU : IsOpen U := (A).domain_open i
  have hCol (j : Fin A.dimension) : ContDiffOn ℝ ∞ (colour j) U :=
    contDiffOn_const.clm_comp
      (((hC i).clm_apply contDiffOn_const).clm_comp contDiffOn_const)
  have hGamma (j k t : Fin A.dimension) : ContDiffOn ℝ ∞ (gamma j k t) U := by
    have h := ((hΓ i).clm_apply
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : A.Model => e j) U)).clm_apply
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : A.Model => e k) U)
    exact ((coord t).contDiff (n := ∞)).comp_contDiffOn h
  have hG (s : Src) (r : ℕ) (b : Fin (q+r) → Fin A.dimension) : ContDiffOn ℝ ∞ (G s r b) U := by
    let T : A.Model → NativeOrdered A.dimension (q+r) Fibre := orderedCovariantTensorJet C s r i
    have hT : ContDiffOn ℝ ∞ T U :=
      orderedCovariantTensorJet_smooth C s (hC)
        (hΓ) r i
    exact (left.contDiff (n := ∞)).comp_contDiffOn
      (orderedEvaluation_smooth T U hT (fun j => e (b j)))
  have dG (s : Src) (r : ℕ) (b : Fin (q+r) → Fin A.dimension) (j : Fin A.dimension) (x : A.Model) (hx : x ∈ U) :
      fderiv ℝ (G s r b) x (e j) =
        G s (r+1) (Fin.cons j b) x - colour j x (G s r b x) +
        ∑ k : Fin (q+r), ∑ t : Fin A.dimension, gamma j (b k) t x • G s r (Function.update b k t) x :=
    nativeBasis_direction B C hC hΓ i q Rq s r b j x hx
  let post (Dmap : A.Model → EndY) (t : InverseTerm A.dimension q) :
      InverseTerm A.dimension q :=
    ⟨t.order,t.slots,t.derivativeSlots,fun x => (Dmap x).comp (t.coefficient x)⟩
  let negGam (j k t : Fin A.dimension) (x : A.Model) : EndY :=
    -(gamma j k t x • ContinuousLinearMap.id ℝ Y)
  have hNeg (j k t : Fin A.dimension) : ContDiffOn ℝ ∞ (negGam j k t) U :=
    ((hGamma j k t).smul contDiffOn_const).neg
  let step (j : Fin A.dimension) (t : InverseTerm A.dimension q) :
      List (InverseTerm A.dimension q) :=
    [⟨t.order,t.slots,t.derivativeSlots,fun x => fderiv ℝ t.coefficient x (e j)⟩,
     ⟨t.order+1,t.slots,Fin.snoc t.derivativeSlots j,t.coefficient⟩]
  have hStepGood (j : Fin A.dimension) (t : InverseTerm A.dimension q)
      (hB : ContDiffOn ℝ ∞ t.coefficient U) (r : InverseTerm A.dimension q)
      (hr : r ∈ step j t) :
      r.order ≤ t.order+1 ∧ ContDiffOn ℝ ∞ r.coefficient U := by
    simp only [step,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr
    · subst r
      exact ⟨Nat.le_succ _, (hB.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const⟩
    · subst r
      exact ⟨le_rfl,hB⟩
  have hStepEval (s : Src) (j : Fin A.dimension) (t : InverseTerm A.dimension q)
      (hB : ContDiffOn ℝ ∞ t.coefficient U) (x : A.Model) (hx : x ∈ U) :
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
  have hPost (s : Src) (Dmap : A.Model → EndY) (ts : List (InverseTerm A.dimension q)) (x : A.Model) :
      ((ts.map (post Dmap)).map (fun r => Eval s r x)).sum =
        (Dmap x) ((ts.map (fun t => Eval s t x)).sum) := by
    rw [clm_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rfl
  induction n with
  | zero =>
    let t : InverseTerm A.dimension q :=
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
    let j : Fin A.dimension := a 0
    let a₀ : Fin (q+n) → Fin A.dimension := Fin.tail a
    have hcons : (Fin.cons j a₀ : Fin ((q+n)+1) → Fin A.dimension) = a := by
      funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · simp only [Fin.cons_zero,j]
      · simp only [Fin.cons_succ,a₀,Fin.tail]
    obtain ⟨ts,hAll,hRep⟩ := ih a₀
    choose tup hUpdAll hUpdRep using
      fun (k : Fin (q+n)) (t : Fin A.dimension) => ih (Function.update a₀ k t)
    let dts := ts.flatMap (step j)
    let cts := ts.map (post (colour j))
    let oneGam (k : Fin (q+n)) (t : Fin A.dimension) := (tup k t).map (post (negGam j (a₀ k) t))
    let gts := (List.ofFn fun k : Fin (q+n) => k).flatMap
      (fun k => (List.ofFn fun t : Fin A.dimension => t).flatMap (oneGam k))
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
      have hp (y : A.Model) (hy : y ∈ U) :
          G s n a₀ y = (ts.map fun t => Eval s t y).sum := hRep s y hy
      have he : G s n a₀ =ᶠ[𝓝 x] (fun y => (ts.map fun t => Eval s t y).sum) :=
        Filter.mem_of_superset (hU.mem_nhds hx) hp
      have hDiff (t : InverseTerm A.dimension q) (ht : t ∈ ts) :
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
            congrArg (fun D : A.Model →L[ℝ] Y => D (e j)) he.fderiv_eq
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
          -(∑ k : Fin (q+n), ∑ t : Fin A.dimension, gamma j (a₀ k) t x • G s n (Function.update a₀ k t) x) := by
        calc
          _ = ∑ k : Fin (q+n), ∑ t : Fin A.dimension, ((oneGam k t).map fun r => Eval s r x).sum := by
            simp only [gts,flatSum,List.map_ofFn,sumOfFn,Function.comp_apply] <;> rfl
          _ = ∑ k : Fin (q+n), ∑ t : Fin A.dimension, -(gamma j (a₀ k) t x • G s n (Function.update a₀ k t) x) := by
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


end P038.CovariantInverse
