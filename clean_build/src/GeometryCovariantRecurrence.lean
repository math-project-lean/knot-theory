import GeometrySourceFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped ContDiff Topology BigOperators
open Set Function
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

namespace P038.CovariantComparison
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  {q : ℕ} {Rq : NativeOrderedTensorData A V B q}

abbrev basisVector (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

def basisCoefficient
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport)
    (n : ℕ) (i : A.Chart) (a : Fin (q+n) → Fin A.dimension) (x : A.Model) : NativeE 3 :=
  Geometry.GG37.nativeColour A V B i (orderedCovariantTensorJet C s n i x
    (fun j => basisVector A.dimension (a j)))

include hC hΓ in
theorem basisCoefficient_smooth
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport)
    (n : ℕ) (i : A.Chart) (a : Fin (q+n) → Fin A.dimension) :
    ContDiffOn ℝ ∞ (basisCoefficient B C s n i a) (A.domain i) := by
  apply (Geometry.GG37.nativeColour A V B i).contDiff.comp_contDiffOn
  exact orderedEvaluation_smooth _ _ (orderedCovariantTensorJet_smooth C s hC hΓ n i) _

def colourCoefficient (i : A.Chart) (j : Fin A.dimension) (x : A.Model) :
    NativeE 3 →L[ℝ] NativeE 3 :=
  ((Geometry.GG37.nativeColour A V B i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (C.coefficient i x (basisVector A.dimension j))).comp
      (Geometry.GG37.nativeColour A V B i).symm.toContinuousLinearEquiv.toContinuousLinearMap

def christoffelCoefficient (i : A.Chart) (j k t : Fin A.dimension) (x : A.Model) : ℝ :=
  (basisVector A.dimension).toBasis.repr
    (C.christoffel i x (basisVector A.dimension j) (basisVector A.dimension k)) t

include hC in
theorem colourCoefficient_smooth (i : A.Chart) (j : Fin A.dimension) :
    ContDiffOn ℝ ∞ (colourCoefficient B C i j) (A.domain i) := by
  apply clmComp_smooth
  · apply clmComp_smooth contDiffOn_const
    exact (hC i).clm_apply contDiffOn_const
  · exact contDiffOn_const

include hΓ in
theorem christoffelCoefficient_smooth (i : A.Chart) (j k t : Fin A.dimension) :
    ContDiffOn ℝ ∞ (christoffelCoefficient C i j k t) (A.domain i) := by
  let L : A.Model →L[ℝ] ℝ := ((basisVector A.dimension).toBasis.coord t).toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn (((hΓ i).clm_apply contDiffOn_const).clm_apply contDiffOn_const)

include hC hΓ in
/-- Ordinary differentiation of each actual colour/basis covariant coefficient,
with every original Christoffel slot and its original sign. -/
theorem basisCoefficient_direction
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport)
    (n : ℕ) (i : A.Chart) (a : Fin (q+n) → Fin A.dimension) (j : Fin A.dimension)
    (x : A.Model) (hx : x ∈ A.domain i) :
    fderiv ℝ (basisCoefficient B C s n i a) x (basisVector A.dimension j) =
      basisCoefficient B C s (n+1) i (Fin.cons j a) x -
        colourCoefficient B C i j x (basisCoefficient B C s n i a x) +
          ∑ k : Fin (q+n), ∑ t : Fin A.dimension,
            christoffelCoefficient C i j (a k) t x •
              basisCoefficient B C s n i (Function.update a k t) x := by
  classical
  let c := Geometry.GG37.nativeColour A V B i
  let e := EuclideanSpace.basisFun (Fin A.dimension) ℝ
  let f (k : ℕ) (b : Fin (q+k) → Fin A.dimension) := basisCoefficient B C s k i b
  change fderiv ℝ (f n a) x (e j) =
    f (n+1) (Fin.cons j a) x - c (C.coefficient i x (e j) (c.symm (f n a x))) +
      ∑ k : Fin (q+n), ∑ t : Fin A.dimension,
        e.toBasis.repr (C.christoffel i x (e j) (e (a k))) t • f n (Function.update a k t) x
  let Fibre := V i
  let T : A.Model → NativeOrdered A.dimension (q+n) Fibre := orderedCovariantTensorJet C s n i
  let w : Fin (q+n) → A.Model := fun k => e (a k)
  let W : Fin ((q+n)+1) → A.Model := Fin.cons (e j) w
  let ev := orderedEvaluation (V := Fibre) w
  let cₗ := c.toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiffOn ℝ ∞ T ((A).domain i) :=
    orderedCovariantTensorJet_smooth C s (hC)
      (hΓ) n i
  have hd : DifferentiableAt ℝ T x :=
    (hs.contDiffAt (((A).domain_open i).mem_nhds hx)).differentiableAt (by simp)
  have hDer : fderiv ℝ (f n a) x (e j) = c ((fderiv ℝ T x (e j)) w) := by
    change fderiv ℝ (cₗ ∘ (ev ∘ T)) x (e j) = _
    have hE := ev.hasFDerivAt.comp x hd.hasFDerivAt
    rw [(cₗ.hasFDerivAt.comp x hE).fderiv] <;> rfl
  have hW0 : W 0 = e j := @Fin.cons_zero (q+n) (fun _ : Fin ((q+n)+1) => A.Model) (e j) w
  have hWT : Fin.tail W = w := @Fin.tail_cons (q+n) (fun _ : Fin ((q+n)+1) => A.Model) (e j) w
  have hWcomp : (fun k : Fin ((q+n)+1) => e ((Fin.cons j a : Fin ((q+n)+1) → Fin A.dimension) k)) = W := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp only [W, Fin.cons_zero]
    · simp only [W, w, Fin.cons_succ]
  let G (k : Fin (q+n)) := C.christoffel i x (e j) (w k)
  let col := C.coefficient i x (e j) (T x w)
  let cor : Fibre := ∑ k : Fin (q+n), T x (Function.update w k (G k))
  have hTang : tangentSlotDifferential (A := A) (V := V) (q := q+n) i (T x) (fun _ => C.christoffel i x (e j)) w = cor := by
    exact tangentSlotDifferential_apply (A := A) (V := V) (q := q+n) i (T x) (fun _ => C.christoffel i x (e j)) w
  have hEq : orderedCovariantTensorJet C s (n+1) i x W =
      (fderiv ℝ T x (e j)) w + col - cor := by
    calc
      _ = orderedCovariantTensor C i T x W :=
        congrArg (fun L : NativeOrdered A.dimension ((q+n)+1) Fibre => L W) (orderedCovariantTensorJet_succ C s n i x)
      _ = (fderiv ℝ T x (W 0)) (Fin.tail W) +
          C.coefficient i x (W 0) (T x (Fin.tail W)) -
          tangentSlotDifferential (A := A) (V := V) (q := q+n) i (T x) (fun _ => C.christoffel i x (W 0)) (Fin.tail W) :=
        orderedCovariantTensor_apply C i T x W
      _ = _ := by
        rw [hW0, hWT, hTang] <;> rfl
  have hnxt : f (n+1) (Fin.cons j a) x = c (orderedCovariantTensorJet C s (n+1) i x W) :=
    congrArg (fun u : Fin ((q+n)+1) → A.Model => c (orderedCovariantTensorJet C s (n+1) i x u)) hWcomp
  have hBack : c.symm (f n a x) = T x w := c.symm_apply_apply (T x w)
  have hUp (k : Fin (q+n)) (t : Fin A.dimension) :
      Function.update w k (e t) = fun l => e ((Function.update a k t) l) := by
    funext l
    by_cases hl : l = k
    · subst l
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hl, w]
  have hSlot (k : Fin (q+n)) :
      c (T x (Function.update w k (G k))) =
        ∑ t : Fin A.dimension, (e.toBasis.repr (G k) t) • f n (Function.update a k t) x := by
    let L := (T x).toContinuousLinearMap w k
    have hL (u : A.Model) : L u = T x (Function.update w k u) :=
      ContinuousMultilinearMap.toContinuousLinearMap_apply _ _ _ _
    calc
      _ = c (L (G k)) := congrArg (fun z : Fibre => c z) (hL (G k)).symm
      _ = c (L (∑ t : Fin A.dimension, (e.toBasis.repr (G k) t) • e t)) :=
        congrArg (fun z : A.Model => c (L z)) (e.toBasis.sum_repr (G k)).symm
      _ = ∑ t : Fin A.dimension, (e.toBasis.repr (G k) t) • c (L (e t)) := by
        simp only [map_sum, map_smul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hL, hUp] <;> rfl
  have hOrd : (fderiv ℝ T x (e j)) w =
      orderedCovariantTensorJet C s (n+1) i x W - col + cor := by
    rw [hEq]
    abel
  have hCor : c cor =
      ∑ k : Fin (q+n), ∑ t : Fin A.dimension, (e.toBasis.repr (G k) t) • f n (Function.update a k t) x := by
    change c (∑ k : Fin (q+n), T x (Function.update w k (G k))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => hSlot k)
  calc
    fderiv ℝ (f n a) x (e j) = c ((fderiv ℝ T x (e j)) w) := hDer
    _ = c (orderedCovariantTensorJet C s (n+1) i x W - col + cor) :=
      congrArg (fun z : Fibre => c z) hOrd
    _ = _ := by
      rw [map_add, map_sub, ← hnxt, hBack, hCor] <;> rfl

end P038.CovariantComparison
