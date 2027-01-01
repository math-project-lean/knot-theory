import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricCoefficients

/-! Leibniz identities for the literal native covariantStep and first jet.
The same native bundle connection, Levi-Civita formula and tangent extensions
are retained. Local differentiability is stated at its actual use site; no
global multiplier, graph realization or Fredholm theorem is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- The actual connection Leibniz rule survives every native LC correction.
Only the differentiated contraction needs a differentiability proof. -/
theorem covariantStep_smul (r : ℕ)
    (T : TensorOnFields (n := n) (V := V) r) (phi : M → ℝ)
    (X : Fin (r + 1) → VectorField (n := n) (M := M)) (q : M)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q)
    (hT : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun p => (⟨p, T (fun i => X i.succ) p⟩ : TotalSpace F V)) q) :
    covariantStep F g A r (fun Y p => phi p • T Y p) X q =
      phi q • covariantStep F g A r T X q +
        mvfderiv (𝓡 n) phi q (X 0 q) • T (fun i => X i.succ) q := by
  have h := A.isCovariantDerivativeOnUniv.leibniz hT hphi
  have he : A (fun p => phi p • T (fun i => X i.succ) p) q (X 0 q) =
      phi q • A (T (fun i => X i.succ)) q (X 0 q) +
        mvfderiv (𝓡 n) phi q (X 0 q) • T (fun i => X i.succ) q := by
    convert congrArg
      (fun L : TangentSpace (𝓡 n) q →L[ℝ] V q => L (X 0 q)) h using 1 <;> rfl
  simp only [covariantStep]
  rw [he, ← Finset.smul_sum]
  module

/-- Exact first native tensor-jet product formula on the actual fields. -/
theorem iteratedCovariantJet_one_smul {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (phi : M → ℝ)
    (X : Fin (p + 1) → VectorField (n := n) (M := M)) (q : M)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q)
    (ha : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, a x (fun i => X i.succ x)⟩ : TotalSpace F V)) q) :
    iteratedCovariantJet F g A (fun x => phi x • a x) 1 X q =
      phi q • iteratedCovariantJet F g A a 1 X q +
        mvfderiv (𝓡 n) phi q (X 0 q) • a q (fun i => X i.succ q) := by
  simpa only [iteratedCovariantJet, tensorRank,
    ContinuousMultilinearMap.smul_apply] using
    covariantStep_smul F g A p (fun Y x => a x (fun i => Y i x))
      phi X q hphi ha

/-- The first native point jet uses the ORIGINAL FiberBundle.extend values.
The scalar correction has the actual derivative slot and all actual old slots. -/
theorem jetAt_one_smul {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (phi : M → ℝ) (q : M)
    (v : Fin (p + 1) → TangentSpace (𝓡 n) q)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q)
    (ha : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, a x (fun i => FiberBundle.extend (Model n) (v i.succ) x)⟩ :
        TotalSpace F V)) q) :
    jetAt F g A (fun x => phi x • a x) 1 q v =
      phi q • jetAt F g A a 1 q v +
        mvfderiv (𝓡 n) phi q (v 0) • a q (fun i => v i.succ) := by
  unfold jetAt
  convert
    iteratedCovariantJet_one_smul F g A a phi
      (fun i => FiberBundle.extend (Model n) (v i)) q hphi ha using 1 <;>
    first | rfl | (simp only [FiberBundle.extend_apply_self] <;> rfl)

/-- A pointwise bound for the SAME native first jet. This retains its scalar
derivative term and does not infer an unproved global Sobolev bound. -/
theorem jetAt_one_smul_norm_le {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (phi : M → ℝ) (q : M)
    (v : Fin (p + 1) → TangentSpace (𝓡 n) q)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q)
    (ha : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, a x (fun i => FiberBundle.extend (Model n) (v i.succ) x)⟩ :
        TotalSpace F V)) q) :
    ‖jetAt F g A (fun x => phi x • a x) 1 q v‖ ≤
      |phi q| * ‖jetAt F g A a 1 q v‖ +
        |mvfderiv (𝓡 n) phi q (v 0)| * ‖a q (fun i => v i.succ)‖ := by
  rw [jetAt_one_smul F g A a phi q v hphi ha]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
