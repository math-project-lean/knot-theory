import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallHomologyConnectingIso
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Same-universe actual standard-simplex positive homology and cycle bounding.
The simplex is the actual capital Convexity.StdSimplex used by TopCat.toSSet.
No H0, subdivision/chain-homotopy, small/full comparison or core claim is made.
SOURCE ONLY candidate: native/import/printer/probe/tests have not been run. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity

open private positiveHomology_isZero_of_id_const_homotopy from
  KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallHomologyConnectingIso

namespace M605Internal

/-- Vertex 0 of the actual same-u lifted standard d-simplex. -/
private noncomputable def simplexVertex (d : ℕ) :
    ULift.{u} (StdSimplex ℝ (Fin (d + 1))) :=
  ULift.up (StdSimplex.single (R := ℝ) (0 : Fin (d + 1)))

/-- Straight-line contraction in the actual capital-StdSimplex weights model. -/
private noncomputable def simplexBaseContraction (d : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id (StdSimplex ℝ (Fin (d + 1))))
      (ContinuousMap.const (StdSimplex ℝ (Fin (d + 1)))
        (StdSimplex.single (R := ℝ) (0 : Fin (d + 1)))) where
  toFun tx :=
    convexCombPair (R := ℝ) (unitInterval.symm tx.1) tx.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
      tx.2 (StdSimplex.single (R := ℝ) (0 : Fin (d + 1)))
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 1))).continuous_iff]
    unfold Function.comp
    refine continuous_pi (fun i => ?_)
    simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ht : Continuous
        (fun tx : unitInterval × StdSimplex ℝ (Fin (d + 1)) => (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous
        (fun tx : unitInterval × StdSimplex ℝ (Fin (d + 1)) => tx.2.weights i) :=
      (StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  map_zero_left x := by
    simp
  map_one_left x := by
    simp

/-- The same straight-line contraction transported by actual ULift.up/down. -/
private noncomputable def simplexContraction (d : ℕ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id (ULift.{u} (StdSimplex ℝ (Fin (d + 1)))))
      (ContinuousMap.const (ULift.{u} (StdSimplex ℝ (Fin (d + 1))))
        (simplexVertex d)) where
  toFun tx := ULift.up ((simplexBaseContraction d) (tx.1, tx.2.down))
  continuous_toFun :=
    continuous_uliftUp.comp
      ((simplexBaseContraction d).continuous_toFun.comp
        (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
  map_zero_left z := by
    change ULift.up ((simplexBaseContraction d) (0, z.down)) = z
    simpa using congrArg
      (fun y : StdSimplex ℝ (Fin (d + 1)) =>
        (ULift.up y : ULift.{u} (StdSimplex ℝ (Fin (d + 1)))))
      ((simplexBaseContraction d).map_zero_left z.down)
  map_one_left z := by
    change ULift.up ((simplexBaseContraction d) (1, z.down)) =
      ULift.up (StdSimplex.single (R := ℝ) (0 : Fin (d + 1)))
    simpa using congrArg
      (fun y : StdSimplex ℝ (Fin (d + 1)) =>
        (ULift.up y : ULift.{u} (StdSimplex ℝ (Fin (d + 1)))))
      ((simplexBaseContraction d).map_one_left z.down)

/-- Explicit weight formula: no opaque contractibility witness is substituted. -/
private theorem simplexContraction_weights (d : ℕ) (t : unitInterval)
    (z : ULift.{u} (StdSimplex ℝ (Fin (d + 1)))) (i : Fin (d + 1)) :
    ((simplexContraction d) (t, z)).down.weights i =
      (1 - (t : ℝ)) * z.down.weights i +
        (t : ℝ) * (StdSimplex.single (R := ℝ) (0 : Fin (d + 1))).weights i := by
  change
    (convexCombPair (R := ℝ) (unitInterval.symm t) t
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
      z.down (StdSimplex.single (R := ℝ) (0 : Fin (d + 1)))).weights i = _
  simp only [StdSimplex.weights_convexCombPair, unitInterval.coe_symm_eq,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem m605_actual_cycle_bounding_of_isZero_homology
    (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (k : ℕ) (hk : k ≠ 0)
    (hzero : IsZero (C.homology k))
    (z : C.X k)
    (hz : (C.d k (k - 1)).hom z = 0) :
    ∃ b : C.X (k + 1), (C.d (k + 1) k).hom b = z := by
  have hExact : C.ExactAt k :=
    (C.exactAt_iff_isZero_homology k).mpr hzero
  have hnext : (ComplexShape.down ℕ).next k = k - 1 := by
    cases k with
    | zero => exact (hk rfl).elim
    | succ n =>
        simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
          (ChainComplex.next_nat_succ n)
  have hsc : (C.sc' (k + 1) k (k - 1)).Exact :=
    (C.exactAt_iff' (k + 1) k (k - 1)
      (ChainComplex.prev ℕ k) hnext).mp hExact
  exact
    (CategoryTheory.ShortComplex.moduleCat_exact_iff
      (C.sc' (k + 1) k (k - 1))).mp hsc z hz

end M605Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexCycleBounding
open M605Internal

/-- Every positive-degree actual rational singular cycle in the actual simplex bounds. -/
theorem actual_simplex_positive_homology_and_cycle_bounding :
∀ (d k : ℕ), k ≠ 0 →
  let Xd : Type u := ULift.{u} (Convexity.StdSimplex ℝ (Fin (d + 1)))
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).obj (TopCat.of Xd))
  IsZero (C.homology k) ∧
    ∀ (z : C.X k), (C.d k (k - 1)).hom z = 0 →
      ∃ b : C.X (k + 1), (C.d (k + 1) k).hom b = z := by
  intro d k hk
  let Xd : Type u := ULift.{u} (Convexity.StdSimplex ℝ (Fin (d + 1)))
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).obj (TopCat.of Xd))
  change IsZero (C.homology k) ∧
    (∀ (z : C.X k), (C.d k (k - 1)).hom z = 0 →
      ∃ b : C.X (k + 1), (C.d (k + 1) k).hom b = z)
  have hzero : IsZero (C.homology k) :=
    positiveHomology_isZero_of_id_const_homotopy.{u}
      R (TopCat.of Xd) (simplexVertex.{u} d) (simplexContraction.{u} d) k hk
  refine ⟨hzero, ?_⟩
  intro z hz
  exact m605_actual_cycle_bounding_of_isZero_homology.{u} C k hk hzero z hz

end KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexCycleBounding
