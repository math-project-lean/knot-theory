import KnotHolonomy.ContractRevision20261109.SourceCollarCoreNorm
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorSubtraction
import KnotHolonomy.ContractRevision20261021.NativeJetLinearity

/-! Actual smooth finite-jet cores form the expected linear range, and
their literal jet values commute with subtraction.  These are generic
tensor statements on the given manifold, not an identification of a cap
with any original disk-parametrized Raw object. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCollarCoreAlgebra
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021 CovariantSobolev

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (mu : Measure M) (p k : ℕ)

include hA in
theorem actualJet_sub (P T : Tensor (n := n) (V := V) p)
    (hP : SmoothTensor F P) (hT : SmoothTensor F T) (j : ℕ) :
    weightedJet F g A b (fun _ => 1) (fun x => P x - T x) j =
      weightedJet F g A b (fun _ => 1) P j -
        weightedJet F g A b (fun _ => 1) T j := by
  have hn := smoothTensor_smul F T hT (fun _ => (-1 : ℝ)) contMDiff_const
  have ha := NativeJetLinearity.weightedJet_add_of_smoothTensor F g A b (fun _ => 1)
    hA P (fun x => (-1 : ℝ) • T x) hP hn j
  rw [NativeJetLinearity.weightedJet_const_smul_of_smoothTensor F g A b (fun _ => 1)
    hA T hT (-1) j] at ha
  simpa only [neg_one_smul,sub_eq_add_neg] using ha

/-- The difference is the same physical tensor difference at every point. -/
def actualCoreSub
    (P T : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k) :
    SmoothFiniteNormCore F g A b mu (fun _ => 1) p k :=
  ⟨(fun x => P.val x-T.val x),smoothTensor_sub F P.val T.val P.property.1 T.property.1,
    fun j => by
      rw [actualJet_sub F g A b hA p P.val T.val P.property.1 T.property.1 j.val]
      exact (P.property.2 j).sub (T.property.2 j)⟩

theorem actualCoreSub_jetLp
    (P T : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k) :
    jetLpMap F g A b mu (fun _ => 1) p k (actualCoreSub F g A b hA mu p k P T) =
      jetLpMap F g A b mu (fun _ => 1) p k P -
        jetLpMap F g A b mu (fun _ => 1) p k T := by
  apply PiLp.ext
  intro j
  change ((actualCoreSub F g A b hA mu p k P T).property.2 j).toLp _ =
    (P.property.2 j).toLp _ - (T.property.2 j).toLp _
  rw [← MemLp.toLp_sub (P.property.2 j) (T.property.2 j)]
  apply (MemLp.toLp_eq_toLp_iff _ _).mpr
  exact Eventually.of_forall (fun x =>
    congrFun (actualJet_sub F g A b hA p P.val T.val P.property.1 T.property.1 j.val) x)

end KnotHolonomy.ContractRevision20261109.SourceCollarCoreAlgebra
