import KnotHolonomy.ProofExecution20261113.OriginalTheActualFiberNeedsOnlyThreeCommutatorActionsForTheAngularDifference

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalTheActualFiberNeedsOnlyThreeCommutatorActionsForTheAngularDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameScalarAngularFormGivesTheExteriorDifferenceWithoutChoosingAnyNewChart

universe u

private theorem derivative_of_reciprocal (t r d s : ℝ)
    (ht : t ≠ 0) (hr : r = t⁻¹) (he : t * s + r * d = 0) :
    s = -(t⁻¹ ^ 2) * d := by
  rw [hr] at he
  apply mul_left_cancel₀ ht
  calc
    t * s = -(t⁻¹ * d) := eq_neg_of_add_eq_zero_left he
    _ = t * (-(t⁻¹ ^ 2) * d) := by
      rw [pow_two, ← mul_assoc, mul_neg, ← mul_assoc, mul_inv_cancel₀ ht, one_mul,
        neg_mul]

theorem the_same_scalar_angular_form_gives_the_exterior_difference_without_choosing_any_new_chart :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    ∀ q : P,
      let V := ASDAdjoint.Fiber E q
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : V => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      ∀ (j n A B X Y D : V) (α β : ℝ),
        ‖j‖ = 1 → ‖n‖ = 1 →
        isC n A X → isC n B Y → isC A B (β • n - α • j - D) →
        let c₀ := ⟪n, j⟫_ℝ
        let u := n + j
        let db := ⟪X, B⟫_ℝ - ⟪Y, A⟫_ℝ + ⟪u, D⟫_ℝ
        let Tan := TangentSpace (𝓡 4) (M := P)
        ∀ (c b₁ b₂ : P → ℝ) (v w : Tan q) (b₃ : ℝ) (h : ℝ → ℝ),
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c →
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b₁ →
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b₂ →
          ContDiff ℝ ∞ h →
          (∀ s, 0 ≤ s → h s = (1 + s)⁻¹) →
          (∀ s, |h s| ≤ 2) →
          c q = c₀ → b₁ q = ⟪u, A⟫_ℝ → b₂ q = ⟪u, B⟫_ℝ →
          mvfderiv (𝓡 4) c q v = ⟪X, j⟫_ℝ →
          mvfderiv (𝓡 4) c q w = ⟪Y, j⟫_ℝ →
          mvfderiv (𝓡 4) b₂ q v - mvfderiv (𝓡 4) b₁ q w - b₃ = db →
          let τ := fun (b : P → ℝ) (p : P) => h (c p) * b p
          |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖A‖ ∧
          |τ b₁ q| ≤ 4 * ‖A‖ ∧
          (0 < c q →
            mvfderiv (𝓡 4) (τ b₂) q v - mvfderiv (𝓡 4) (τ b₁) q w -
              h (c q) * b₃ = β - α) := by
  intro K disk ν omega S W P E q V op isC j n A B X Y D α β hj hn hX hY hD c₀ u db Tan
    c b₁ b₂ v w b₃ h hc hb₁ hb₂ hh hr hbound hq hA hB hv hw hd τ
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  have hpair :=
    the_actual_fiber_needs_only_three_commutator_actions_for_the_angular_difference
      S q j n A B X Y D α β hj hn hX hY hD
  refine ⟨?_, ?_, ?_⟩
  · rw [hv]
    exact hpair.1
  · have hu : ‖u‖ ≤ 2 := by
      calc
        ‖u‖ ≤ ‖n‖ + ‖j‖ := norm_add_le _ _
        _ = 2 := by rw [hn, hj]; norm_num
    change |h (c q) * b₁ q| ≤ _
    rw [abs_mul, hA]
    calc
      _ ≤ 2 * (‖u‖ * ‖A‖) :=
        mul_le_mul (hbound _) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by norm_num)
      _ ≤ 2 * (2 * ‖A‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (norm_nonneg A)) (by norm_num)
      _ = 4 * ‖A‖ := by ring
  intro hpos
  have ht : 1 + c q ≠ 0 := by linarith
  have hval := hr (c q) hpos.le
  let k : P → ℝ := h ∘ c
  let one : P → ℝ := fun _ => 1
  have hk : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ k := hh.contMDiff.comp hc
  have ho : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ one := contMDiff_const
  have dc := hc.mdifferentiable (by simp) q
  have dk := hk.mdifferentiable (by simp) q
  have do' := ho.mdifferentiable (by simp) q
  have he : (one + c) * k =ᶠ[𝓝 q] one := by
    filter_upwards [(hc.continuous.continuousAt (x := q)).eventually (lt_mem_nhds hpos)] with p hp
    change (1 + c p) * h (c p) = 1
    change 0 < c p at hp
    rw [hr _ hp.le, mul_inv_cancel₀ (by linarith : 1 + c p ≠ 0)]
  have de : mvfderiv (𝓡 4) ((one + c) * k) q = mvfderiv (𝓡 4) one q := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    ext t
    rfl
  have dz : mvfderiv (𝓡 4) one q = 0 := mvfderiv_const (1 : ℝ)
  rw [mvfderiv_mul (do'.add dc) dk, mvfderiv_add do' dc, dz, zero_add] at de
  have deriv (t : Tan q) :
      mvfderiv (𝓡 4) k q t = -((1 + c q)⁻¹ ^ 2) * mvfderiv (𝓡 4) c q t := by
    apply derivative_of_reciprocal _ (h (c q)) _ _ ht hval
    exact DFunLike.congr_fun de t
  have product (b : P → ℝ) (hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b) (t : Tan q) :
      mvfderiv (𝓡 4) (τ b) q t =
        (1 + c q)⁻¹ * mvfderiv (𝓡 4) b q t +
          b q * (-((1 + c q)⁻¹ ^ 2) * mvfderiv (𝓡 4) c q t) := by
    change mvfderiv (𝓡 4) (k * b) q t = _
    rw [mvfderiv_mul dk (hb.mdifferentiable (by simp) q)]
    change h (c q) * mvfderiv (𝓡 4) b q t + b q * mvfderiv (𝓡 4) k q t = _
    rw [hval, deriv]
  rw [product b₂ hb₂, product b₁ hb₁, hval]
  calc
    _ = (1 + c q)⁻¹ *
          (mvfderiv (𝓡 4) b₂ q v - mvfderiv (𝓡 4) b₁ q w - b₃) -
        ((1 + c q)⁻¹) ^ 2 *
          (mvfderiv (𝓡 4) c q v * b₂ q - mvfderiv (𝓡 4) c q w * b₁ q) := by ring
    _ = β - α := by
      rw [hd, hv, hw, hB, hA, hq]
      exact hpair.2 (show 1 + c₀ ≠ 0 by rw [← hq]; exact ht)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    ∀ q : P,
      let V := ASDAdjoint.Fiber E q
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : V => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      ∀ (j n A B X Y D : V) (α β : ℝ),
        ‖j‖ = 1 → ‖n‖ = 1 →
        isC n A X → isC n B Y → isC A B (β • n - α • j - D) →
        let c₀ := ⟪n, j⟫_ℝ
        let u := n + j
        let db := ⟪X, B⟫_ℝ - ⟪Y, A⟫_ℝ + ⟪u, D⟫_ℝ
        let Tan := TangentSpace (𝓡 4) (M := P)
        ∀ (c b₁ b₂ : P → ℝ) (v w : Tan q) (b₃ : ℝ) (h : ℝ → ℝ),
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c →
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b₁ →
          ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b₂ →
          ContDiff ℝ ∞ h →
          (∀ s, 0 ≤ s → h s = (1 + s)⁻¹) →
          (∀ s, |h s| ≤ 2) →
          c q = c₀ → b₁ q = ⟪u, A⟫_ℝ → b₂ q = ⟪u, B⟫_ℝ →
          mvfderiv (𝓡 4) c q v = ⟪X, j⟫_ℝ →
          mvfderiv (𝓡 4) c q w = ⟪Y, j⟫_ℝ →
          mvfderiv (𝓡 4) b₂ q v - mvfderiv (𝓡 4) b₁ q w - b₃ = db →
          let τ := fun (b : P → ℝ) (p : P) => h (c p) * b p
          |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖A‖ ∧
          |τ b₁ q| ≤ 4 * ‖A‖ ∧
          (0 < c q →
            mvfderiv (𝓡 4) (τ b₂) q v - mvfderiv (𝓡 4) (τ b₁) q w -
              h (c q) * b₃ = β - α) := the_same_scalar_angular_form_gives_the_exterior_difference_without_choosing_any_new_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameScalarAngularFormGivesTheExteriorDifferenceWithoutChoosingAnyNewChart
