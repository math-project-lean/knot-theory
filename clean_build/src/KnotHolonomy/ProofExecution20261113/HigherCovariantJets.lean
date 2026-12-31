import KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth

noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "HIGHER_COVARIANT_JETS:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.HigherCovariantJets
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {p : ℕ}
variable (g : SmoothMetric (n := n) M)
  (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
  (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
  (hAlocal : ∀ (U : Set M), IsOpen U → ContMDiffCovariantDerivativeOn (F := F) ∞ A.toFun U)

private def smoothJetData : (k : ℕ) →
    {S : Tensor (n := n) (V := Bundle.Trivial M F) (tensorRank p k) // SmoothTensor F S}
  | 0 => ⟨T, hT⟩
  | k + 1 =>
    let prev := smoothJetData k
    ⟨fun q => firstTensor F g A prev.1 prev.2 q,
      firstTensor_smooth F g A prev.1 prev.2 hAlocal⟩

def smoothJetTensor (k : ℕ) : Tensor (n := n) (V := Bundle.Trivial M F) (tensorRank p k) :=
  (smoothJetData F g A T hT hAlocal k).1

theorem smoothJetTensor_zero : smoothJetTensor F g A T hT hAlocal 0 = T := by
  rfl

theorem smoothJetTensor_smooth (k : ℕ) : SmoothTensor F (smoothJetTensor F g A T hT hAlocal k) :=
  (smoothJetData F g A T hT hAlocal k).2

theorem smoothJetTensor_succ (k : ℕ) :
    smoothJetTensor F g A T hT hAlocal (k + 1) =
      fun q => firstTensor F g A (smoothJetTensor F g A T hT hAlocal k)
        (smoothJetTensor_smooth F g A T hT hAlocal k) q := by
  rfl

run_cmd Lean.logInfo "HIGHER_COVARIANT_JETS:DATA_NOT_PASS"

theorem iteratedCovariantJet_eq_smoothJetTensor_on (k : ℕ) (U : Set M) (hU : IsOpen U)
    (X : Fin (tensorRank p k) → VectorField (n := n) (M := M))
    (hX : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 n) M)) U)
    (q : M) (hq : q ∈ U) :
    iteratedCovariantJet F g A T k X q =
      smoothJetTensor F g A T hT hAlocal k q (fun i => X i q) := by
  induction k generalizing U q with
  | zero => rfl
  | succ k ih =>
    change Fin (tensorRank p k + 1) → VectorField (n := n) (M := M) at X
    let Y : Fin (tensorRank p k) → VectorField (n := n) (M := M) := fun i => X i.succ
    let S := smoothJetTensor F g A T hT hAlocal k
    have hY : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
        (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 n) M)) U := fun i => hX i.succ
    have heval := tensorEvaluation_contMDiffOn F S
      (smoothJetTensor_smooth F g A T hT hAlocal k) U hU Y hY
    have heq : ∀ x ∈ U, iteratedCovariantJet F g A T k Y x = S x (fun i => Y i x) := by
      intro x hx
      exact ih U hU Y hY x hx
    have hsection : (fun x => iteratedCovariantJet F g A T k Y x) =ᶠ[𝓝 q]
        (fun x => S x (fun i => Y i x)) := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact heq x hx
    have htotal : (fun x => (⟨x, iteratedCovariantJet F g A T k Y x⟩ :
        TotalSpace F (Bundle.Trivial M F))) =ᶠ[𝓝 q]
        (fun x => (⟨x, S x (fun i => Y i x)⟩ : TotalSpace F (Bundle.Trivial M F))) := by
      filter_upwards [hsection] with x hx
      rw [hx]
    have hnew := (heval q hq).contMDiffAt (hU.mem_nhds hq)
    have hold := hnew.congr_of_eventuallyEq htotal
    have hcov := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hold.mdifferentiableAt (by simp)) (hnew.mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set M) ∈ 𝓝 q) hsection
    have hupdate (i : Fin (tensorRank p k)) :
        ∀ j, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
          (fun x => (⟨x, Function.update Y i (leviCivitaFormula g (Y i) (X 0)) j x⟩ :
            TangentBundle (𝓡 n) M)) U := by
      intro j
      by_cases h : j = i
      · subst j
        simpa using leviCivitaFormula_contMDiffOn g U hU (X 0) (Y i) (hX (show Fin (tensorRank p k + 1) from 0)) (hY i)
      · simpa [Function.update, h] using hY j
    have hcorr (i : Fin (tensorRank p k)) :
        iteratedCovariantJet F g A T k (Function.update Y i (leviCivitaFormula g (Y i) (X 0))) q =
          S q (fun j => Function.update Y i (leviCivitaFormula g (Y i) (X 0)) j q) :=
      ih U hU _ (hupdate i) q hq
    have hstep : covariantStep F g A (tensorRank p k) (iteratedCovariantJet F g A T k) X q =
        covariantStep F g A (tensorRank p k) (fun Z x => S x (fun i => Z i x)) X q := by
      simp only [covariantStep]
      change A (iteratedCovariantJet F g A T k Y) q (X 0 q) - _ =
        A (fun x => S x (fun i => Y i x)) q (X 0 q) - _
      rw [hcov]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact hcorr i
    change covariantStep F g A (tensorRank p k) (iteratedCovariantJet F g A T k) X q = _
    rw [hstep, smoothJetTensor_succ]
    exact covariantStep_eq_firstTensor F g A S
      (smoothJetTensor_smooth F g A T hT hAlocal k) q X
      (fun i => (hX i q hq).contMDiffAt (hU.mem_nhds hq))

run_cmd Lean.logInfo "HIGHER_COVARIANT_JETS:ITERATED_NOT_PASS"

theorem smoothJetTensor_full_value (k : ℕ) (q : M) :
    ⇑(smoothJetTensor F g A T hT hAlocal k q) = fun v => jetAt F g A T k q v := by
  funext v
  have hex (i : Fin (tensorRank p k)) :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 n) (k := ∞) (Model n) (v i)
  choose s hs hsmooth using hex
  have hsall : (⋂ i, s i) ∈ 𝓝 q := Filter.iInter_mem.mpr hs
  obtain ⟨U, hUsub, hU, hq⟩ := mem_nhds_iff.mp hsall
  have hX : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, FiberBundle.extend (Model n) (v i) x⟩ : TangentBundle (𝓡 n) M)) U := by
    intro i
    exact (hsmooth i).mono (fun x hx => (Set.mem_iInter.mp (hUsub hx)) i)
  have h := iteratedCovariantJet_eq_smoothJetTensor_on F g A T hT hAlocal k U hU
    (fun i => FiberBundle.extend (Model n) (v i)) hX q hq
  simpa [jetAt, FiberBundle.extend_apply_self] using h.symm

run_cmd Lean.logInfo "HIGHER_COVARIANT_JETS:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.HigherCovariantJets
