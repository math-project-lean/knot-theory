import GeometryCovariantRecurrence

/-! Dimension-generic port of the exact P033 finite ordinary/covariant expansion.
The primitive C is the supplied native connection and its literal LC coefficients;
no completed norm estimate or expansion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2

namespace P038.CovariantExpansion
universe u v w
variable {D : ℕ}
private abbrev Y := NativeE 3
private abbrev EndY := Y →L[ℝ] Y

structure OrdinaryTerm (D q : ℕ) where
  order : ℕ
  slots : Fin (q+order) → Fin D
  coefficient : NativeE D → NativeE 3 →L[ℝ] NativeE 3

def outerDerivative {D : ℕ} :
    List (Fin D) → (NativeE D → NativeE 3) → NativeE D → NativeE 3
  | [], f => f
  | j :: js, f => fun x =>
      fderiv ℝ (outerDerivative js f) x
        (EuclideanSpace.basisFun (Fin D) ℝ j)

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

private theorem hasFDeriv_list {ι : Type v} (ts : List ι) (p : ι → NativeE D → Y) (x : NativeE D)
    (h : ∀ t ∈ ts, DifferentiableAt ℝ (p t) x) :
    HasFDerivAt (fun y => (ts.map fun t => p t y).sum)
      (ts.map fun t => fderiv ℝ (p t) x).sum x := by
  induction ts with
  | nil => simpa using (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (0:Y)))
  | cons a ts ih =>
    have ha := (h a (List.mem_cons_self ..)).hasFDerivAt
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ha.add ht

private theorem deriv_list {ι : Type v} (ts : List ι) (p : ι → NativeE D → Y) (x e : NativeE D)
    (h : ∀ t ∈ ts, DifferentiableAt ℝ (p t) x) :
    fderiv ℝ (fun y => (ts.map fun t => p t y).sum) x e =
      (ts.map fun t => fderiv ℝ (p t) x e).sum := by
  rw [(hasFDeriv_list ts p x h).fderiv]
  clear h
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [ih]

private theorem deriv_apply (B : NativeE D → EndY) (G : NativeE D → Y) (x e : NativeE D)
    (hB : DifferentiableAt ℝ B x) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun y => B y (G y)) x e =
      (fderiv ℝ B x e) (G x) + B x (fderiv ℝ G x e) := by
  rw [(hB.hasFDerivAt.clm_apply hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  exact add_comm _ _

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

abbrev nativeBasis (i : A.Chart) (q : ℕ) (Rq : NativeOrderedTensorData A V B q)
    (s : NativeCompactCore.Core A (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport)
    (n : ℕ) (a : Fin (q+n) → Fin A.dimension) :=
  P038.CovariantComparison.basisCoefficient B C s n i a

include hC hΓ in
theorem nativeBasis_direction (i : A.Chart) (q : ℕ) (Rq : NativeOrderedTensorData A V B q)
    (s : NativeCompactCore.Core A (fun k => NativeOrdered A.dimension q (V k)) Rq.toNativeLinearTransport)
    (n : ℕ) (a : Fin (q+n) → Fin A.dimension) (j : Fin A.dimension)
    (x : A.Model) (hx : x ∈ A.domain i) :
    let c := Geometry.GG37.nativeColour A V B i
    let e := EuclideanSpace.basisFun (Fin A.dimension) ℝ
    let f := nativeBasis B C i q Rq s
    fderiv ℝ (f n a) x (e j) = f (n+1) (Fin.cons j a) x -
      c (C.coefficient i x (e j) (c.symm (f n a x))) +
        ∑ k : Fin (q+n), ∑ t : Fin A.dimension,
          e.toBasis.repr (C.christoffel i x (e j) (e (a k))) t • f n (Function.update a k t) x :=
  P038.CovariantComparison.basisCoefficient_direction B C hC hΓ s n i a j x hx


include hC hΓ in
theorem ordinaryExpansion
    (i : (A).Chart)
    (q : ℕ)
    (Rq : NativeOrderedTensorData (A) (V)
      (B) q)
    (n : ℕ) (a : Fin (q+n) → Fin A.dimension) (js : List (Fin A.dimension)) :
    let U := (A).domain i
    ∃ ts : List (OrdinaryTerm A.dimension q),
      (∀ t ∈ ts, t.order ≤ n + js.length ∧ ContDiffOn ℝ ∞ t.coefficient U) ∧
      ∀ (s : NativeCompactCore.Core (A)
          (fun b => NativeOrdered A.dimension q (V b)) Rq.toNativeLinearTransport)
        (x : A.Model) (hx : x ∈ U),
        outerDerivative js
            (nativeBasis B C i q Rq s n a) x =
          (ts.map (fun t => t.coefficient x
            (nativeBasis B C i q Rq s t.order t.slots x))).sum := by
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
  let Eval (s : Src) (b : OrdinaryTerm A.dimension q) (x : A.Model) : Y :=
    b.coefficient x (G s b.order b.slots x)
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
  let tangent (j : Fin A.dimension) (b : OrdinaryTerm A.dimension q)
      (k : Fin (q+b.order)) (t : Fin A.dimension) : OrdinaryTerm A.dimension q :=
    ⟨b.order,Function.update b.slots k t,fun x => gamma j (b.slots k) t x • b.coefficient x⟩
  let step (j : Fin A.dimension) (b : OrdinaryTerm A.dimension q) :
      List (OrdinaryTerm A.dimension q) :=
    [⟨b.order,b.slots,fun x => fderiv ℝ b.coefficient x (e j)⟩,
     ⟨b.order+1,Fin.cons j b.slots,b.coefficient⟩,
     ⟨b.order,b.slots,fun x => -(b.coefficient x).comp (colour j x)⟩] ++
    (List.ofFn fun k : Fin (q+b.order) => k).flatMap
      (fun k => List.ofFn fun t : Fin A.dimension => tangent j b k t)
  have hStepGood (j : Fin A.dimension) (b : OrdinaryTerm A.dimension q)
      (hB : ContDiffOn ℝ ∞ b.coefficient U) (r : OrdinaryTerm A.dimension q)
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
  have hStepEval (s : Src) (j : Fin A.dimension) (b : OrdinaryTerm A.dimension q)
      (hB : ContDiffOn ℝ ∞ b.coefficient U) (x : A.Model) (hx : x ∈ U) :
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
    let t : OrdinaryTerm A.dimension q := ⟨n,a,fun _ => ContinuousLinearMap.id ℝ Y⟩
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
      change fderiv ℝ (outerDerivative js (G s n a)) x (e j) =
        ((ts.flatMap (step j)).map fun t => Eval s t x).sum
      have hEq : outerDerivative js (G s n a) =ᶠ[𝓝 x]
          (fun y => (ts.map fun t => Eval s t y).sum) :=
        Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hPrev s y hy)
      have hDiff (b : OrdinaryTerm A.dimension q) (hb : b ∈ ts) :
          DifferentiableAt ℝ (Eval s b) x :=
        ((((hAll b hb).2.clm_apply (hG s b.order b.slots)).contDiffAt
          (hU.mem_nhds hx)).differentiableAt (by simp))
      calc
        _ = fderiv ℝ (fun y => (ts.map fun t => Eval s t y).sum) x (e j) :=
          congrArg (fun T : A.Model →L[ℝ] Y => T (e j)) hEq.fderiv_eq
        _ = (ts.map fun t => fderiv ℝ (Eval s t) x (e j)).sum :=
          deriv_list ts (Eval s) x (e j) hDiff
        _ = (ts.map fun t => ((step j t).map fun b => Eval s b x).sum).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro b hb
          exact hStepEval s j b (hAll b hb).2 x hx
        _ = _ := (flatSum ts (step j) (fun t => Eval s t x)).symm

end P038.CovariantExpansion
