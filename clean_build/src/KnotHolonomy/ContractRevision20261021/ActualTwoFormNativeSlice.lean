import KnotHolonomy.ContractRevision20261021.ActualNativeJetSlices
import KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
SOURCE ONLY. Fix the ordered derivative arguments of the SAME actual native
jet. Its original last two slots form a continuous alternating map, by the
already derived native slot-swap identity. No new jet or two-form is chosen.

The finite-basis extensionality helper only reconstructs an actual two-form
from its six pair values. It adds no analytic condition and does not itself
assert Hodge commutation, intrinsic norm equality, MemLp, or core membership.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualNativeJetSlotAlgebra ActualNativeJetSlices
open ActualTwoFormJetAlternation ActualHodgeSmoothTensor

section Extensionality
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The six original pair values determine the SAME alternating map in any
genuine four-dimensional tangent basis. -/
theorem actualTwoForm_eq_of_basis_pairs (basis : Module.Basis (Fin 4) ℝ V)
    (A B : V [⋀^Fin 2]→L[ℝ] W)
    (h : ∀ k : Fin 6,
      actualTwoFormFrameCoefficient A basis k =
        actualTwoFormFrameCoefficient B basis k) : A = B := by
  have hm : A.toMultilinearMap = B.toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ : Fin 2 => basis)
    intro index
    have hargs : (fun i : Fin 2 => basis (index i)) =
        ![basis (index 0), basis (index 1)] := by
      funext i
      fin_cases i <;> rfl
    change A (fun i => basis (index i)) = B (fun i => basis (index i))
    rw [hargs, actualTwoForm_pairExpansion, actualTwoForm_pairExpansion]
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k]
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg
    (fun C : MultilinearMap ℝ (fun _ : Fin 2 => V) W => C v) hm
end Extensionality

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

/-- The original two-slot slice of the actual recursive native jet. The
continuous multilinear part is literal repeated currying of that jet. -/
def actualTwoFormNativeSlice (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (q : ASDGeometry.Complement G) (leading : Fin j → TangentSpace (𝓡 4) q),
      TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j q leading
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  let T := (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
    (fun x => (F x).toContinuousMultilinearMap) hF j).val q
  refine
    { toContinuousMultilinearMap := nativeJetSlice 2 j T leading
      map_eq_zero_of_eq' := ?_ }
  intro v i l hil hne
  have h01 : v (0 : Fin 2) = v 1 := by
    fin_cases i <;> fin_cases l <;> simp_all
  have htail : (fun k : Fin 2 => v (Equiv.swap (0 : Fin 2) 1 k)) = v := by
    funext k
    fin_cases k
    · simpa using h01.symm
    · simpa using h01
  have hargs :
      (fun k => nativeJetConcat 2 j leading v
        (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) j k)) =
        nativeJetConcat 2 j leading v := by
    simpa only [htail] using
      nativeJetConcat_reindex (Equiv.swap (0 : Fin 2) 1) j leading v
  have hswap := actualTwoForm_nativeSmoothTensorJet_swap E J g Aref Dref b F hF j q
    (nativeJetConcat 2 j leading v)
  change T (fun k => nativeJetConcat 2 j leading v
      (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) j k)) =
    -T (nativeJetConcat 2 j leading v) at hswap
  rw [hargs] at hswap
  have htwo : (2 : ℝ) • T (nativeJetConcat 2 j leading v) = 0 := by
    simpa only [two_smul] using (eq_neg_iff_add_eq_zero.mp hswap)
  change nativeJetSlice 2 j T leading v = 0
  rw [nativeJetSlice_apply]
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Evaluation exposes the SAME native tensor on the same ordered list;
no alternating projection or new representative is inserted. -/
theorem actualTwoFormNativeSlice_apply (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (q : ASDGeometry.Complement G) (leading : Fin j → TangentSpace (𝓡 4) q)
      (tail : Fin 2 → TangentSpace (𝓡 4) q),
      actualTwoFormNativeSlice E J g Aref Dref b F hF j q leading tail =
        (nativeSmoothTensorJet ASDAdjoint.AdjointModel b g Dref.val Dref.property.1
          (fun x => (F x).toContinuousMultilinearMap) hF j).val q
          (nativeJetConcat 2 j leading tail) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j q leading tail
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact nativeJetSlice_apply 2 j _ leading tail

#print axioms actualTwoForm_eq_of_basis_pairs
#print axioms actualTwoFormNativeSlice_apply
end KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice
