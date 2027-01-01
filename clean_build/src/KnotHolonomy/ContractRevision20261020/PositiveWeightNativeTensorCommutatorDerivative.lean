import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutator
import KnotHolonomy.ContractRevision20261020.NativeCovariantTensorChart

/-!
The actual original tensor connection differentiates the actual adjoint bracket
tensor on disjoint slots. The original LC correction sum splits into precisely
the old slots of the first and second tensor. Every derivative is taken with
the same genuine Dref; the global-section Leibniz theorem is applied to actual
smooth contractions, not postulated for a tensor product connection.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

section FinFamilies
variable {T : Type*} {p r : ℕ}

theorem nativeFinFamily_update_castAdd
    (v : Fin (p+r) → T) (i : Fin p) (X : T) :
    (fun j => Function.update v (Fin.castAdd r i) X (Fin.castAdd r j)) =
      Function.update (fun j => v (Fin.castAdd r j)) i X := by
  classical
  funext j
  by_cases hj : j = i
  · subst j; simp
  · have hn : Fin.castAdd r j ≠ Fin.castAdd r i := by
      intro h
      have hh : j.val = i.val :=
        congrArg (fun z : Fin (p+r) => z.val) h
      exact hj (Fin.ext hh)
    simp only [Function.update_of_ne hj,Function.update_of_ne hn]

theorem nativeFinFamily_update_natAdd
    (v : Fin (p+r) → T) (i : Fin r) (X : T) :
    (fun j => Function.update v (Fin.natAdd p i) X (Fin.natAdd p j)) =
      Function.update (fun j => v (Fin.natAdd p j)) i X := by
  classical
  funext j
  by_cases hj : j = i
  · subst j; simp
  · have hn : Fin.natAdd p j ≠ Fin.natAdd p i := by
      intro h
      apply hj
      apply Fin.ext
      have hh : p + j.val = p + i.val := congrArg Fin.val h
      omega
    simp only [Function.update_of_ne hj,Function.update_of_ne hn]

theorem nativeFinFamily_update_castAdd_right
    (v : Fin (p+r) → T) (i : Fin p) (X : T) :
    (fun j => Function.update v (Fin.castAdd r i) X (Fin.natAdd p j)) =
      (fun j => v (Fin.natAdd p j)) := by
  funext j
  apply Function.update_of_ne
  intro h
  have hh : p + j.val = i.val := congrArg Fin.val h
  omega

theorem nativeFinFamily_update_natAdd_left
    (v : Fin (p+r) → T) (i : Fin r) (X : T) :
    (fun j => Function.update v (Fin.natAdd p i) X (Fin.castAdd r j)) =
      (fun j => v (Fin.castAdd r j)) := by
  funext j
  apply Function.update_of_ne
  intro h
  have hh : j.val = p + i.val := congrArg Fin.val h
  omega

end FinFamilies

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeWeakCurvatureConstruction NativeCurvatureUniqueness
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

/-- The literal original LC sum partitions into the two original tensor
slot sets, with no additional correction or changed tangent values. -/
theorem nativeTensorCommutator_LCCorrection {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (X : ASDConfiguration.VectorField (G := G))
    (Y : Fin (p+r) → ASDConfiguration.VectorField (G := G))
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    nativeTensorLCCorrection g (nativeTensorCommutator E a b) X Y q =
      actualCommutator (E.Fiber q)
        (nativeTensorLCCorrection g a X (fun i => Y (Fin.castAdd r i)) q)
        (b q (fun j => Y (Fin.natAdd p j) q)) +
      actualCommutator (E.Fiber q)
        (a q (fun i => Y (Fin.castAdd r i) q))
        (nativeTensorLCCorrection g b X (fun j => Y (Fin.natAdd p j)) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  classical
  unfold nativeTensorLCCorrection
  rw [Fin.sum_univ_add]
  simp only [nativeTensorCommutator_apply, nativeFinFamily_update_castAdd,
    nativeFinFamily_update_natAdd,nativeFinFamily_update_castAdd_right,
    nativeFinFamily_update_natAdd_left]
  change (∑ i : Fin p, commutatorContinuous (E.Fiber q)
      (a q (Function.update (fun l => Y (Fin.castAdd r l) q) i
        (leviCivitaFormula g (Y (Fin.castAdd r i)) X q)))
      (b q (fun j => Y (Fin.natAdd p j) q))) +
    (∑ j : Fin r, commutatorContinuous (E.Fiber q)
      (a q (fun i => Y (Fin.castAdd r i) q))
      (b q (Function.update (fun l => Y (Fin.natAdd p l) q) j
        (leviCivitaFormula g (Y (Fin.natAdd p j)) X q)))) =
    commutatorContinuous (E.Fiber q)
      (∑ i : Fin p, a q (Function.update (fun l => Y (Fin.castAdd r l) q) i
        (leviCivitaFormula g (Y (Fin.castAdd r i)) X q)))
      (b q (fun j => Y (Fin.natAdd p j) q)) +
    commutatorContinuous (E.Fiber q)
      (a q (fun i => Y (Fin.castAdd r i) q))
      (∑ j : Fin r, b q (Function.update (fun l => Y (Fin.natAdd p l) q) j
        (leviCivitaFormula g (Y (Fin.natAdd p j)) X q)))
  simp only [map_sum, ContinuousLinearMap.sum_apply]

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The same original covariantStep obeys the exact tensor commutator
Leibniz rule on genuinely smooth original vector fields. -/
theorem nativeTensorCommutator_covariantStep_on_fields {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel a → SmoothTensor AdjointModel b →
      ∀ (W : Fin (p+r+1) → ASDConfiguration.VectorField (G := G)),
        (∀ i, ASDConfiguration.SmoothVectorField (W i)) →
        ∀ q : ASDGeometry.Complement G,
    covariantStep AdjointModel g Dref.val (p+r)
      (fun Y x => nativeTensorCommutator E a b x (fun i => Y i x)) W q =
    actualCommutator (E.Fiber q)
      (covariantStep AdjointModel g Dref.val p (fun Y x => a x (fun i => Y i x))
        (Fin.cons (W 0) (fun i => W (Fin.castAdd r i).succ)) q)
      (b q (fun j => W (Fin.natAdd p j).succ q)) +
    actualCommutator (E.Fiber q)
      (a q (fun i => W (Fin.castAdd r i).succ q))
      (covariantStep AdjointModel g Dref.val r (fun Y x => b x (fun j => Y j x))
        (Fin.cons (W 0) (fun j => W (Fin.natAdd p j).succ)) q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb W hW q
  let T : Section E := fun x => a x (fun i => W (Fin.castAdd r i).succ x)
  let S : Section E := fun x => b x (fun j => W (Fin.natAdd p j).succ x)
  have hT : SmoothSection E J T := by
    intro x
    exact smoothTensor_contraction_contMDiffAt AdjointModel a ha x
      (fun i => W (Fin.castAdd r i).succ) (fun i => hW (Fin.castAdd r i).succ x)
  have hS : SmoothSection E J S := by
    intro x
    exact smoothTensor_contraction_contMDiffAt AdjointModel b hb x
      (fun j => W (Fin.natAdd p j).succ) (fun j => hW (Fin.natAdd p j).succ x)
  have hD := nativeAdjointCommutator_leibniz E J Aref Dref T S hT hS q (W 0 q)
  have hLC := nativeTensorCommutator_LCCorrection E g a b (W 0) (fun i => W i.succ) q
  simp only [nativeCovariantStep_eq_action, nativeTensorStepAction, Fin.cons_zero,
    Fin.cons_succ]
  change Dref.val (fun x => actualCommutator (E.Fiber x) (T x) (S x)) q (W 0 q) -
      nativeTensorLCCorrection g (nativeTensorCommutator E a b) (W 0) (fun i => W i.succ) q =
    actualCommutator (E.Fiber q)
      (Dref.val T q (W 0 q) -
        nativeTensorLCCorrection g a (W 0) (fun i => W (Fin.castAdd r i).succ) q) (S q) +
    actualCommutator (E.Fiber q) (T q)
      (Dref.val S q (W 0 q) -
        nativeTensorLCCorrection g b (W 0) (fun j => W (Fin.natAdd p j).succ) q)
  rw [hD,hLC]
  change commutatorContinuous (E.Fiber q) (Dref.val T q (W 0 q)) (S q) +
      commutatorContinuous (E.Fiber q) (T q) (Dref.val S q (W 0 q)) -
      (commutatorContinuous (E.Fiber q)
        (nativeTensorLCCorrection g a (W 0) (fun i => W (Fin.castAdd r i).succ) q) (S q) +
        commutatorContinuous (E.Fiber q) (T q)
        (nativeTensorLCCorrection g b (W 0) (fun j => W (Fin.natAdd p j).succ) q)) =
    commutatorContinuous (E.Fiber q)
      (Dref.val T q (W 0 q) -
        nativeTensorLCCorrection g a (W 0) (fun i => W (Fin.castAdd r i).succ) q) (S q) +
    commutatorContinuous (E.Fiber q) (T q)
      (Dref.val S q (W 0 q) -
        nativeTensorLCCorrection g b (W 0) (fun j => W (Fin.natAdd p j).succ) q)
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  abel

/-- Exact pointwise derivative of the same actual bracket tensor, on arbitrary
original tangent values. Smooth fields are constructed to realize those values. -/
theorem nativeTensorCommutator_covariantTensor_apply {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor AdjointModel a) (hb : SmoothTensor AdjointModel b)
      (q : ASDGeometry.Complement G) (X : TangentSpace (𝓡 4) q)
      (v : Fin (p+r) → TangentSpace (𝓡 4) q),
    nativeCovariantTensor AdjointModel g Dref.val (nativeTensorCommutator E a b)
      (nativeTensorCommutator_smooth E J a b ha hb) q (Fin.cons X v) =
    actualCommutator (E.Fiber q)
      (nativeCovariantTensor AdjointModel g Dref.val a ha q
        (Fin.cons X (fun i => v (Fin.castAdd r i))))
      (b q (fun j => v (Fin.natAdd p j))) +
    actualCommutator (E.Fiber q)
      (a q (fun i => v (Fin.castAdd r i)))
      (nativeCovariantTensor AdjointModel g Dref.val b hb q
        (Fin.cons X (fun j => v (Fin.natAdd p j)))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb q X v
  let values : Fin (p+r+1) → TangentSpace (𝓡 4) q := Fin.cons X v
  have hvalues (i : Fin (p+r+1)) :
      ∃ W : ASDConfiguration.VectorField (G := G),
        ASDConfiguration.SmoothVectorField W ∧ W q = values i :=
    smoothVectorField_value_exists (G := G) q (values i)
  choose W hW hWq using hvalues
  change ∀ i, W i q =
    (Fin.cons X v : Fin (p+r+1) → TangentSpace (𝓡 4) q) i at hWq
  have hfields := nativeTensorCommutator_covariantStep_on_fields
    E J g Aref Dref a b ha hb W hW q
  have hprod := nativeCovariantTensor_on_differentiable_fields AdjointModel g Dref.val
    (nativeTensorCommutator E a b) (nativeTensorCommutator_smooth E J a b ha hb) W q
    (fun i => (hW i q).mdifferentiableAt (by simp))
  have hleft := nativeCovariantTensor_on_differentiable_fields AdjointModel g Dref.val
    a ha (Fin.cons (W 0) (fun i => W (Fin.castAdd r i).succ)) q
    (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hW 0 q).mdifferentiableAt (by simp)
      · exact (hW (Fin.castAdd r j).succ q).mdifferentiableAt (by simp))
  have hright := nativeCovariantTensor_on_differentiable_fields AdjointModel g Dref.val
    b hb (Fin.cons (W 0) (fun j => W (Fin.natAdd p j).succ)) q
    (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hW 0 q).mdifferentiableAt (by simp)
      · exact (hW (Fin.natAdd p j).succ q).mdifferentiableAt (by simp))
  rw [← hprod,← hleft,← hright] at hfields
  have hw : (fun i => W i q) = Fin.cons X v := funext hWq
  have hwl : (fun i =>
      (Fin.cons (W 0) (fun j => W (Fin.castAdd r j).succ) :
        Fin (p+1) → ASDConfiguration.VectorField (G := G)) i q) =
      Fin.cons X (fun j => v (Fin.castAdd r j)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ,hWq]
  have hwr : (fun i =>
      (Fin.cons (W 0) (fun j => W (Fin.natAdd p j).succ) :
        Fin (r+1) → ASDConfiguration.VectorField (G := G)) i q) =
      Fin.cons X (fun j => v (Fin.natAdd p j)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ,hWq]
  simpa only [hw,hwl,hwr,hWq,Fin.cons_succ] using hfields

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
