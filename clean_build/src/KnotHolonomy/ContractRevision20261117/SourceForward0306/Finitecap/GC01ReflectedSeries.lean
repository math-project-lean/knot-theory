import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NormalRescale
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01TaylorSum
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def reflectedFunction4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) (f : EuclideanSpace ℝ (Fin 4) → F) (z : EuclideanSpace ℝ (Fin 4)) : F :=
  ∑ j : Fin (N+1), reflectionWeights N j • f (normalRescale4 (reflectionNode N j) z)

def reflectedSeries4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) (P : EuclideanSpace ℝ (Fin 4) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 4)) F)
    (z : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin 4)) F :=
  ∑ j : Fin (N+1), reflectionWeights N j •
    (P (normalRescale4 (reflectionNode N j) z) k).compContinuousLinearMap
      (fun _ => normalRescale4 (reflectionNode N j))

theorem reflectedFunction4_boundary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) (f : EuclideanSpace ℝ (Fin 4) → F) (z : EuclideanSpace ℝ (Fin 4))
    (hz : z.ofLp 0 = 0) : reflectedFunction4 N f z = f z := by
  unfold reflectedFunction4
  simp_rw [normalRescale4_boundary_fixed _ z hz]
  rw [← Finset.sum_smul]
  have hm := reflectionWeights_moments N ⟨0,Nat.succ_pos N⟩
  simp only [pow_zero,mul_one] at hm
  rw [hm,one_smul]

theorem reflectedSeries4_boundary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N k : ℕ) (hk : k ≤ N)
    (P : EuclideanSpace ℝ (Fin 4) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 4)) F)
    (z : EuclideanSpace ℝ (Fin 4)) (hz : z.ofLp 0 = 0) :
    reflectedSeries4 N P z k = P z k := by
  unfold reflectedSeries4
  simp_rw [normalRescale4_boundary_fixed _ z hz]
  exact normalRescale4_reflection_jet N k hk (P z k)

theorem reflectedSeries4_hasTaylor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) {S T : Set (EuclideanSpace ℝ (Fin 4))}
    {f : EuclideanSpace ℝ (Fin 4) → F}
    {P : EuclideanSpace ℝ (Fin 4) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 4)) F}
    (hf : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) f P S)
    (hmap : ∀ j : Fin (N+1), MapsTo (normalRescale4 (reflectionNode N j)) T S) :
    HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) (reflectedFunction4 N f) (reflectedSeries4 N P) T := by
  have hj (j : Fin (N+1)) := taylorSeries_const_smul
    ((hf.compContinuousLinearMap (normalRescale4 (reflectionNode N j))).mono (hmap j))
    (reflectionWeights N j)
  have hs := taylorSeries_finset_sum hj Finset.univ
  have heqf : (∑ j : Fin (N+1), fun x => reflectionWeights N j •
      (f ∘ normalRescale4 (reflectionNode N j)) x) = reflectedFunction4 N f := by
    funext z
    simp only [reflectedFunction4,Finset.sum_apply,Function.comp_apply]
  have heqP : (∑ j : Fin (N+1), fun x k => reflectionWeights N j •
      (P (normalRescale4 (reflectionNode N j) x) k).compContinuousLinearMap
        (fun _ => normalRescale4 (reflectionNode N j))) = reflectedSeries4 N P := by
    ext z k v
    simp [reflectedSeries4,Finset.sum_apply]
  rw [heqf] at hs
  exact Eq.mp (congrArg (fun Q : EuclideanSpace ℝ (Fin 4) →
      FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 4)) F =>
      HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) (reflectedFunction4 N f) Q T) heqP) hs

#print axioms reflectedFunction4_boundary
#print axioms reflectedSeries4_boundary
#print axioms reflectedSeries4_hasTaylor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
