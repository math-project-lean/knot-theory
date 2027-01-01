import KnotHolonomy.ContractRevision20261021.ActualNativeJetTopologicalSlices
import KnotHolonomy.ContractRevision20261021.ActualHodgeNativeSlices
import KnotHolonomy.ContractRevision20261021.CovariantSobolev
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeMetricNorm

/-!
SOURCE ONLY. The literal tensorRank sum is split into its unchanged ordered
derivative prefix and its original two slots. On every such prefix the SAME
actual jet is the original alternating two-form slice. The original Hodge
isometry on all sixteen ordered metric-frame entries therefore gives the
NEW coefficient norm equality at every actual native jet order.

The old coefficient expression occurs only inside a pointwise scalar norm
identity. No old vector measurability, MemLp or old/new Lp equivalence is
used. The arbitrary scalar weight multiplies the NEW input and output once.
NEW measurable admission and the actual orbifold core are separate steps.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJetNorm
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open ActualNativeJetSlotAlgebra ActualNativeJetSlices ActualNativeJetTopologicalSlices
open ActualTwoFormNativeSlice ActualHodgeNativeSlices ActualHodgeSmoothTensor

section FiniteSums
variable {A B : Type*} [Fintype A] [AddCommMonoid B]

/-- Split one literal leading tuple entry. No permutation is introduced. -/
theorem nativeTuple_sum_cons (n : ℕ) (f : (Fin (n+1) → A) → B) :
    (∑ v : Fin (n+1) → A, f v) =
      ∑ x : A, ∑ rest : Fin n → A, f (Fin.cons x rest) := by
  classical
  have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A))
    (fun v : A × (Fin n → A) => f (Fin.cons v.1 v.2)) f (by intro v; rfl)
  simpa only [Fintype.sum_prod_type] using h.symm

/-- Sum over the literal tensorRank by the SAME ordered leading and tail
tuples. The proof follows the original prepend recursion exactly. -/
theorem nativeJetConcat_sum (p : ℕ) :
    ∀ (j : ℕ) (f : (Fin (tensorRank p j) → A) → B),
      (∑ index : Fin (tensorRank p j) → A, f index) =
        ∑ leading : Fin j → A, ∑ tail : Fin p → A,
          f (nativeJetConcat p j leading tail) := by
  classical
  intro j
  induction j with
  | zero =>
      intro f
      simp only [tensorRank, nativeJetConcat_zero, Fintype.sum_unique]
  | succ j ih =>
      intro f
      calc
        (∑ index : Fin (tensorRank p (j+1)) → A, f index) =
            ∑ x : A, ∑ rest : Fin (tensorRank p j) → A,
              f (Fin.cons x rest) := nativeTuple_sum_cons (tensorRank p j) f
        _ = ∑ x : A, ∑ leading : Fin j → A, ∑ tail : Fin p → A,
              f (Fin.cons x (nativeJetConcat p j leading tail)) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact ih (fun rest => f (Fin.cons x rest))
        _ = ∑ leading : Fin (j+1) → A, ∑ tail : Fin p → A,
              f (nativeJetConcat p (j+1) leading tail) := by
          simpa only [nativeJetConcat_succ, Fin.cons_zero, Fin.cons_succ] using
            (nativeTuple_sum_cons j (fun leading : Fin (j+1) → A =>
              ∑ tail : Fin p → A, f (nativeJetConcat p (j+1) leading tail))).symm

/-- The original two slots retain all ordered pairs, including both signs. -/
theorem nativeFinTwo_sum (f : (Fin 2 → A) → B) :
    (∑ v : Fin 2 → A, f v) = ∑ i : A, ∑ l : A, f ![i,l] := by
  classical
  have h := Fintype.sum_equiv (finTwoArrowEquiv A) f
    (fun v : A × A => f ![v.1,v.2]) (by
      intro v
      apply congrArg f
      funext i
      fin_cases i <;> rfl)
  simpa only [Fintype.sum_prod_type] using h
end FiniteSums

section TensorSum
variable {n : ℕ} {E₀ V : Type*}
  [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The same tensor norm sum, with no change of its actual arguments. -/
theorem nativeJetMetricSum_eq_slices (e : Fin n → E₀) (j : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank 2 j) => E₀) V) :
    (∑ index : Fin (tensorRank 2 j) → Fin n,
      ‖T (fun t => e (index t))‖^2) =
      ∑ leading : Fin j → Fin n, ∑ i : Fin n, ∑ l : Fin n,
        ‖topologicalNativeJetSlice 2 j T (fun t => e (leading t)) ![e i,e l]‖^2 := by
  classical
  rw [nativeJetConcat_sum 2 j]
  apply Finset.sum_congr rfl
  intro leading hleading
  rw [nativeFinTwo_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  have htail : (fun t : Fin 2 => e (![i,l] t)) = ![e i,e l] := by
    funext t
    fin_cases t <;> rfl
  rw [topologicalNativeJetSlice_apply, nativeJetConcat_map, htail]
end TensorSum

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Isometry of the SAME actual native jet in the NEW metric coefficients.
The scalar old-frame identity is used only at this fixed point. -/
theorem actualHodge_nativeMetricTensor_norm_sq (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (q : ASDGeometry.Complement G),
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
        ASDAdjoint.AdjointModel g b
        (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
          (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)
          (actualHodge_smoothTensor E J b g F hF) j).val q‖^2 =
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
        ASDAdjoint.AdjointModel g b
        (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
          (fun x => (F x).toContinuousMultilinearMap) hF j).val q‖^2 := by
  classical
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j q
  rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient_norm_eq_original,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient_norm_eq_original,
    actualWeightedTensor_norm_sq, actualWeightedTensor_norm_sq]
  rw [nativeJetMetricSum_eq_slices _ j, nativeJetMetricSum_eq_slices _ j]
  apply Finset.sum_congr rfl
  intro leading hleading
  have hs := actualHodge_nativeJetSlice_eq E J b g Aref Dref F hF j q
    (fun t => KnotHolonomy.FullContracts20261013.CovariantSobolev.metricFrame
      g q (leading t))
  have hn := nativeHodgeAt_metric_ordered_norm_sq G g q
    (actualTwoFormNativeSlice E J g Aref Dref b F hF j q
      (fun t => KnotHolonomy.FullContracts20261013.CovariantSobolev.metricFrame
        g q (leading t)))
  rw [← hs] at hn
  simpa only [actualTwoFormNativeSlice_apply, topologicalNativeJetSlice_apply] using hn

/-- Every actual jet order has the same NEW scalar coefficient norm under
the original Hodge map. Any common scalar weight is applied exactly once.
No measurability or integrability assertion is inferred in this theorem. -/
theorem actualHodge_weightedJet_norm (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap))
      (weight : ASDGeometry.Complement G → ℝ) (j : ℕ)
      (q : ASDGeometry.Complement G),
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g Dref.val b weight
        (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap) j q‖ =
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g Dref.val b weight
        (fun x => (F x).toContinuousMultilinearMap) j q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF weight j q
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (actualHodge_nativeMetricTensor_norm_sq E J b g Aref Dref F hF j q)
  rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_eq_nativeSmoothTensorJet
      ASDAdjoint.AdjointModel g Dref.val b Dref.property.1 weight
      (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)
      (actualHodge_smoothTensor E J b g F hF) j,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_eq_nativeSmoothTensorJet
      ASDAdjoint.AdjointModel g Dref.val b Dref.property.1 weight
      (fun x => (F x).toContinuousMultilinearMap) hF j]
  simpa only [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
    norm_smul] using congrArg (fun value : ℝ => ‖weight q‖ * value) hnorm

#print axioms nativeTuple_sum_cons
#print axioms nativeJetConcat_sum
#print axioms nativeFinTwo_sum
#print axioms nativeJetMetricSum_eq_slices
#print axioms actualHodge_nativeMetricTensor_norm_sq
#print axioms actualHodge_weightedJet_norm
end KnotHolonomy.ContractRevision20261021.ActualHodgeNativeJetNorm
