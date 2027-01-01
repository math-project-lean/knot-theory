import P036OriginalNativeDeckGraph

/-! Finite assembly of actual native-deck/E12 matrix images. The resulting
L2 slots are proved to be the classical derivatives of the SAME finite
sum of functions; convergence is then pulled back through the original
E03 graph isometry. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036FiniteMatrixGraphAssembly
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeInvariantSmoothing NativeWeakJetFaithfulness
open P036OriginalCoefficientSmoothing P036OriginalDeckGraphSmoothing
open KnotHolonomy.P036OriginalNativeDeckGraph
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (i : OriginalNativeChart S)
variable {ι : Type} [Fintype ι]
variable (g : ι → ZMod (originalNativeOrder S i)) (r out m : ℕ)
variable (Q : Set (NativeE 4)) (hQ : IsCompact Q)
variable (P : ι → NativeE 4 → NativeE r →L[ℝ] NativeE out)
variable (hPQ : ∀ l, tsupport (P l) ⊆ Q) (hP : ∀ l, ContDiff ℝ ∞ (P l))

def matrixField (f : ι → SchwartzGraphCore 4 r m) (x : NativeE 4) : NativeE out :=
  ∑ l, P l x (schwartzReadout 4 r m (f l) (originalNativeDeck S i (g l) x))

include hP in
theorem matrixField_smooth (f : ι → SchwartzGraphCore 4 r m) :
    ContDiff ℝ ∞ (matrixField S i g r out m P f) := by
  apply ContDiff.sum
  intro l hl
  exact (hP l).clm_apply
    (((schwartzReadout 4 r m (f l)).smooth ⊤).comp (originalNativeDeck S i (g l)).contDiff)

include hPQ in
theorem matrixField_outside (f : ι → SchwartzGraphCore 4 r m)
    (x : NativeE 4) (hx : x ∉ Q) :
    matrixField S i g r out m P f x = 0 := by
  apply Finset.sum_eq_zero
  intro l hl
  have hz : P l x = 0 := by
    by_contra h
    exact hx (hPQ l (subset_closure h))
  rw [hz]
  rfl

include hQ hPQ in
theorem matrixField_compact (f : ι → SchwartzGraphCore 4 r m) :
    HasCompactSupport (matrixField S i g r out m P f) := by
  apply hQ.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hQ.isClosed
  intro x hx
  by_contra hn
  exact hx (matrixField_outside S i g r out m Q P hPQ f x hn)

def matrixFieldCore (f : ι → SchwartzGraphCore 4 r m) : SchwartzGraphCore 4 out m :=
  compactGraphCore 4 out m (matrixField S i g r out m P f)
    (matrixField_smooth S i g r out m P hP f)
    (matrixField_compact S i g r out m Q hQ P hPQ f)

@[simp] theorem matrixFieldCore_value (f : ι → SchwartzGraphCore 4 r m) :
    (schwartzReadout 4 out m (matrixFieldCore S i g r out m Q hQ P hPQ hP f) :
      NativeE 4 → NativeE out) = matrixField S i g r out m P f := rfl

def matrixTarget (f : ι → SchwartzGraphCore 4 r m) : MatrixJetTarget 4 out m :=
  ∑ l, completedMatrixCLM 4 r out m Q hQ (P l) (hPQ l)
    ((hP l).of_le (by exact_mod_cast le_top))
    (nativeDeckCore S r m i (g l) (f l) : SchwartzGraphCompletion 4 r m)

/-- Exact actual derivative readback of the whole finite matrix/deck sum. -/
theorem matrixTarget_ae (f : ι → SchwartzGraphCore 4 r m) (n : Fin (m+1)) :
    (fun x => (matrixTarget S i g r out m Q hQ P hPQ hP f n :
      NativeE 4 → TensorCoefficientHilbert 4 out n) x) =ᵐ[volume]
      fun x => tensorCoefficientCLM 4 out n
        (iteratedFDeriv ℝ n (matrixField S i g r out m P f) x) := by
  have h := finiteLpSum_readback (d := 4) Finset.univ
    (fun l => completedMatrixCLM 4 r out m Q hQ (P l) (hPQ l)
      ((hP l).of_le (by exact_mod_cast le_top))
      (nativeDeckCore S r m i (g l) (f l) : SchwartzGraphCompletion 4 r m) n)
    (fun l x => tensorCoefficientCLM 4 out n
      (iteratedFDeriv ℝ n (fun y => P l y
        (schwartzReadout 4 r m (f l) (originalNativeDeck S i (g l) y))) x))
    (fun l => nativeDeck_matrix_ae S r out m i (g l) (f l) Q hQ (P l) (hPQ l)
      ((hP l).of_le (by exact_mod_cast le_top)) n)
  simp only [matrixTarget, Finset.sum_apply]
  refine h.trans (Filter.Eventually.of_forall ?_)
  intro x
  have hd := iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (n := (n : ℕ)) (x := x)
    (u := Finset.univ)
    (f := fun l y => P l y
      (schwartzReadout 4 r m (f l) (originalNativeDeck S i (g l) y)))
    (fun l hl => ((hP l).clm_apply
      (((schwartzReadout 4 r m (f l)).smooth ⊤).comp
        (originalNativeDeck S i (g l)).contDiff)).of_le
          (by exact_mod_cast le_top) |>.contDiffAt)
  change _ = tensorCoefficientCLM 4 out n
    (iteratedFDeriv ℝ n (fun y => ∑ l, P l y
      (schwartzReadout 4 r m (f l) (originalNativeDeck S i (g l) y))) x)
  rw [hd, map_sum]

/-- The assembled target slots are the original graph image of the actual
assembled compact smooth function, not a separately assigned jet tuple. -/
theorem matrixFieldCore_graph (f : ι → SchwartzGraphCore 4 r m) :
    completedGraphJets 4 out m
      (matrixFieldCore S i g r out m Q hQ P hPQ hP f : SchwartzGraphCompletion 4 out m) =
        matrixTarget S i g r out m Q hQ P hPQ hP f := by
  funext n
  apply Lp.ext
  have hleft := graphCore_slot_ae 4 out m
    (matrixFieldCore S i g r out m Q hQ P hPQ hP f) n
  rw [matrixFieldCore_value] at hleft
  exact hleft.trans (matrixTarget_ae S i g r out m Q hQ P hPQ hP f n).symm

theorem matrixTarget_tendsto (f : ℕ → ι → SchwartzGraphCore 4 r m)
    (z : ι → SchwartzGraphCore 4 r m)
    (hf : ∀ l, Tendsto (fun j => (f j l : SchwartzGraphCompletion 4 r m)) atTop
      (𝓝 (z l : SchwartzGraphCompletion 4 r m))) :
    Tendsto (fun j => matrixTarget S i g r out m Q hQ P hPQ hP (f j))
      atTop (𝓝 (matrixTarget S i g r out m Q hQ P hPQ hP z)) := by
  exact tendsto_finset_sum Finset.univ (fun l hl =>
    nativeDeck_matrix_tendsto S r out m i (g l) (fun j => f j l) (z l) (hf l)
      Q hQ (P l) (hPQ l) ((hP l).of_le (by exact_mod_cast le_top)))

/-- Simultaneous convergence of every finite classical jet of the actual
finite deck/matrix assembly in the SAME adopted graph completion. -/
theorem matrixFieldCore_tendsto (f : ℕ → ι → SchwartzGraphCore 4 r m)
    (z : ι → SchwartzGraphCore 4 r m)
    (hf : ∀ l, Tendsto (fun j => (f j l : SchwartzGraphCompletion 4 r m)) atTop
      (𝓝 (z l : SchwartzGraphCompletion 4 r m))) :
    Tendsto
      (fun j => (matrixFieldCore S i g r out m Q hQ P hPQ hP (f j) :
        SchwartzGraphCompletion 4 out m)) atTop
      (𝓝 (matrixFieldCore S i g r out m Q hQ P hPQ hP z :
        SchwartzGraphCompletion 4 out m)) := by
  have ht := matrixTarget_tendsto S i g r out m Q hQ P hPQ hP f z hf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn := (ht.sub (tendsto_const_nhds
    (x := matrixTarget S i g r out m Q hQ P hPQ hP z))).norm
  have hn0 : Tendsto
      (fun j => ‖matrixTarget S i g r out m Q hQ P hPQ hP (f j) -
        matrixTarget S i g r out m Q hQ P hPQ hP z‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using hn
  convert hn0 using 1
  funext j
  rw [← completedGraphJets_norm, map_sub, matrixFieldCore_graph, matrixFieldCore_graph]

#print axioms matrixTarget_ae
#print axioms matrixFieldCore_graph
#print axioms matrixFieldCore_tendsto
end KnotHolonomy.P036FiniteMatrixGraphAssembly

