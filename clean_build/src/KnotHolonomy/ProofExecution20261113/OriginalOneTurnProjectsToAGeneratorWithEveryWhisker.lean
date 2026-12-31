import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Topology
open KnotHolonomy.Topology.CircleFundamentalGroup
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12800000
set_option maxRecDepth 9000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTurnProjectsToAGeneratorWithEveryWhisker

open Path.Homotopic.Quotient

private def whisker {X : Type} [TopologicalSpace X] {b x : X}
    (p : Path.Homotopic.Quotient b x) : FundamentalGroup X x →* FundamentalGroup X b where
  toFun a := FundamentalGroup.fromPath ((p.trans a.toPath).trans p.symm)
  map_one' := by
    change (p.trans (refl x)).trans p.symm = refl b
    rw [trans_refl, trans_symm]
  map_mul' a c := by
    change (p.trans (c.toPath.trans a.toPath)).trans p.symm =
      ((p.trans c.toPath).trans p.symm).trans ((p.trans a.toPath).trans p.symm)
    simp only [trans_assoc]
    rw [← trans_assoc p.symm p, symm_trans, refl_trans]

private theorem whisker_onto {X : Type} [TopologicalSpace X] {b x : X}
    (p : Path.Homotopic.Quotient b x) (a : FundamentalGroup X b) :
    ∃ c, whisker p c = a := by
  refine ⟨FundamentalGroup.fromPath ((p.symm.trans a.toPath).trans p), ?_⟩
  change (p.trans ((p.symm.trans a.toPath).trans p)).trans p.symm = a.toPath
  simp only [trans_assoc, trans_symm, trans_refl]
  rw [← trans_assoc p p.symm, trans_symm, refl_trans]

private theorem second_injective {X : Type} [TopologicalSpace X]
    (h : X ≃ₜ (↥(Metric.ball (0 : ℂ) 1) × Circle)) (x : X)
    (f : ContinuousMap X Circle) (hf : ∀ y, f y = (h y).2 / (h x).2)
    (hx : f x = 1) : Injective (FundamentalGroup.mapOfEq f hx) := by
  let D := ↥(Metric.ball (0 : ℂ) 1)
  have hconv : Convex ℝ (Metric.ball (0 : ℂ) 1) := by
    intro y hy z hz a b ha hb hab
    rw [Metric.mem_ball, dist_zero_right] at hy hz ⊢
    calc
      ‖a • y + b • z‖ ≤ ‖a • y‖ + ‖b • z‖ := norm_add_le _ _
      _ = a * ‖y‖ + b * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max ‖y‖ ‖z‖ + b * max ‖y‖ ‖z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max ‖y‖ ‖z‖ := by rw [← add_mul, hab, one_mul]
      _ < 1 := max_lt hy hz
  let _ : ContractibleSpace D := hconv.contractibleSpace
    ⟨(h x).1.val, (h x).1.property⟩
  let u : ContinuousMap X D := ⟨fun y => (h y).1, h.continuous.fst⟩
  let v : ContinuousMap (D × Circle) X :=
    ⟨fun z => h.symm (z.1, z.2 * (h x).2),
      h.symm.continuous.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))⟩
  have hv : v (u x, 1) = x := by
    change h.symm ((h x).1, 1 * (h x).2) = x
    rw [one_mul]
    exact h.symm_apply_apply x
  let back := fun (q : Path.Homotopic.Quotient (u x) (u x))
      (r : Path.Homotopic.Quotient (1 : Circle) 1) =>
    ((Path.Homotopic.prod q r).map v).cast hv.symm hv.symm
  have recover (a : Path.Homotopic.Quotient x x) :
      back (a.map u) (FundamentalGroup.mapOfEq f hx (FundamentalGroup.fromPath a)).toPath = a := by
    rw [FundamentalGroup.mapOfEq_apply]
    induction a using Path.Homotopic.Quotient.ind with
    | mk γ =>
      change mk ((((γ.map u.continuous).prod
        ((γ.map f.continuous).cast hx.symm hx.symm)).map v.continuous).cast hv.symm hv.symm) = mk γ
      apply congrArg mk
      apply Path.ext
      funext t
      change h.symm ((h (γ t)).1, f (γ t) * (h x).2) = γ t
      rw [hf, div_mul_cancel]
      exact h.symm_apply_apply _
  intro a c hac
  have hu : a.toPath.map u = c.toPath.map u := by
    obtain ⟨α, hα⟩ := mk_surjective a.toPath
    obtain ⟨β, hβ⟩ := mk_surjective c.toPath
    rw [← hα, ← hβ, ← mk_map, ← mk_map]
    exact Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic _ _)
  change a.toPath = c.toPath
  exact (recover a.toPath).symm.trans
    ((congrArg₂ back hu (congrArg FundamentalGroup.toPath hac)).trans (recover c.toPath))

theorem one_positive_turn_in_the_circle_coordinate_of_the_disk_product_generates_every_based_loop_class :
  ∀ (X : Type) [TopologicalSpace X]
    (h : X ≃ₜ (↥(Metric.ball (0 : ℂ) 1) × Circle)) (x : X) (m : Path x x),
    (∀ t : unitInterval, (h (m t)).2 = (h (m 0)).2 * Circle.exp (2 * Real.pi * (t : ℝ))) →
    ∀ (b : X) (p : Path.Homotopic.Quotient b x) (a : FundamentalGroup X b),
      ∃ n : ℤ, a =
        (FundamentalGroup.fromPath ((p.trans (Path.Homotopic.Quotient.mk m)).trans p.symm)) ^ n := by
  intro X inst h x m hm b p a
  let f : ContinuousMap X Circle :=
    ⟨fun y => (h y).2 / (h x).2, by
      simp only [div_eq_mul_inv]
      exact h.continuous.snd.mul continuous_const⟩
  have hx : f x = 1 := div_self' _
  let F := FundamentalGroup.mapOfEq f hx
  have hF : Injective F := second_injective h x f (fun _ => rfl) hx
  let M := FundamentalGroup.fromPath (mk m)
  have hM : F M = positiveClass := by
    unfold F
    rw [FundamentalGroup.mapOfEq_apply]
    change mk ((m.map f.continuous).cast hx.symm hx.symm) = mk positiveLoop
    apply congrArg mk
    apply Path.ext
    funext t
    change (h (m t)).2 / (h x).2 = Circle.exp (2 * Real.pi * (t : ℝ))
    rw [hm t, m.source, mul_comm, mul_div_cancel_right]
  obtain ⟨c, hc⟩ := whisker_onto p a
  let n := (circlePi1EquivInt (F c)).toAdd
  have he : c = M ^ n := by
    apply hF
    apply circlePi1EquivInt.injective
    rw [map_zpow, hM, map_zpow, positive_generator_normalization, ← ofAdd_zsmul]
    simp [n]
  refine ⟨n, ?_⟩
  change a = (whisker p M) ^ n
  rw [← hc, he, map_zpow]

end KnotHolonomy.ProofExecution20261113.OriginalOneTurnProjectsToAGeneratorWithEveryWhisker
