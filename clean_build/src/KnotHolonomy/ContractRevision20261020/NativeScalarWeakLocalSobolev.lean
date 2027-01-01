import KnotHolonomy.ContractRevision20261020.NativeScalarWeakH1Graph

/-! Compact-test weak derivatives of the SAME actual scalar give a
quantitative local four-dimensional Sobolev estimate. A genuine fixed
cutoff supplies the Schwartz test identities and is one on the region
where the original scalar is measured. No global smoothness is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators SchwartzMap LineDeriv
namespace KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open NativeCovariantCalculus

theorem nativeBoundedContinuous_scalar_product_L2_le
    (psi f : Model 4 → ℝ) (hpsi : Continuous psi) (hf : MemLp f 2 volume)
    (B : ℝ) (hB : ∀ z, ‖psi z‖ ≤ B) :
    eLpNorm (fun z => psi z*f z) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hpsi.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Eventually.of_forall (fun z => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))

theorem nativeScalarCompactTest_L4_compact_bound (C : Set (Model 4)) (hC : IsCompact C) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧
      ∀ (f : Model 4 → ℝ) (g : Fin 4 → Model 4 → ℝ)
        (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume),
      (∀ i (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
        (∫ z, f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
          -(∫ z, g i z * test z)) →
      eLpNorm f 4 (volume.restrict C) ≤
        L * (eLpNorm f 2 volume + ∑ i, eLpNorm (g i) 2 volume) := by
  obtain ⟨psi,hpsi,hcompact,hsub,hone,hrange⟩ :=
    nativeCompactCutoff_exists C univ hC isOpen_univ (subset_univ C)
  obtain ⟨B0,hB0⟩ := hcompact.exists_bound_of_continuousOn hpsi.continuous.continuousOn
  obtain ⟨B1,hB1⟩ := hcompact.exists_bound_of_continuousOn
    (hpsi.continuous_fderiv (by simp)).continuousOn
  let B := max 0 (max B0 B1)
  have hBpos : 0 ≤ B := le_max_left _ _
  have hBpsi (z : Model 4) : ‖psi z‖ ≤ B := by
    by_cases hz : z ∈ tsupport psi
    · exact (hB0 z hz).trans ((le_max_left B0 B1).trans (le_max_right 0 _))
    · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      exact hBpos
  have hBDpsi (z : Model 4) : ‖fderiv ℝ psi z‖ ≤ B := by
    by_cases hz : z ∈ tsupport psi
    · exact (hB1 z hz).trans ((le_max_right B0 B1).trans (le_max_right 0 _))
    · rw [fderiv_of_notMem_tsupport ℝ hz,norm_zero]
      exact hBpos
  have hpartial (i : Fin 4) (z : Model 4) :
      ‖fderiv ℝ psi z (EuclideanWeakGraph.ambientDirections i)‖ ≤ B := by
    calc
      _ ≤ ‖fderiv ℝ psi z‖ * ‖EuclideanWeakGraph.ambientDirections i‖ :=
        (fderiv ℝ psi z).le_opNorm _
      _ = ‖fderiv ℝ psi z‖ := by
        rw [show ‖EuclideanWeakGraph.ambientDirections i‖ = 1 from
          (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i,mul_one]
      _ ≤ B := hBDpsi z
  obtain ⟨L,hL,hbound⟩ := nativeScalarSmoothTest_L4_compact_bound C hC
  refine ⟨L*(5*ENNReal.ofReal B),
    ENNReal.mul_ne_top hL (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),?_⟩
  intro f g hf hg hweak
  let F := fun z => psi z*f z
  let D := fun i z => psi z*g i z +
    fderiv ℝ psi z (EuclideanWeakGraph.ambientDirections i)*f z
  have hfl : LocallyL2 univ f := fun K _ _ => hf.restrict K
  have hgl (i : Fin 4) : LocallyL2 univ (g i) := fun K _ _ => (hg i).restrict K
  have hFD (i : Fin 4) : MemLp F 2 volume ∧ MemLp (D i) 2 volume :=
    nativeLocalWeakDirectional_cutoff_memLp univ f (g i)
      (EuclideanWeakGraph.ambientDirections i) hfl (hgl i)
      psi hpsi hcompact hsub
  have hF : MemLp F 2 volume := (hFD 0).1
  have hD : ∀ i, MemLp (D i) 2 volume := fun i => (hFD i).2
  have hW : ∀ i (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
      (∫ z, F z*fderiv ℝ test z (EuclideanWeakGraph.ambientDirections i)) =
        -(∫ z, D i z*test z) := by
    intro i test htest
    have hh := nativeLocalWeakDirectional_cutoff_allSmooth_test_identity
      univ f (g i) (EuclideanWeakGraph.ambientDirections i) hfl (hgl i)
      (by
        intro test ht hc _
        have h := hweak i test ht hc
        change (∫ z, f z*fderiv ℝ test z (EuclideanWeakGraph.ambientDirections i)) = _ at h
        linarith)
      psi hpsi hcompact hsub test htest
    change (∫ z, D i z*test z) = -(∫ z, F z*fderiv ℝ test z _) at hh
    linarith
  let E := eLpNorm f 2 volume + ∑ i : Fin 4, eLpNorm (g i) 2 volume
  have hFbound : eLpNorm F 2 volume ≤ ENNReal.ofReal B * E :=
    (nativeBoundedContinuous_scalar_product_L2_le psi f hpsi.continuous hf B hBpsi).trans
      (mul_le_mul_right (le_add_right le_rfl) (ENNReal.ofReal B))
  have hDbound (i : Fin 4) : eLpNorm (D i) 2 volume ≤ ENNReal.ofReal B * E := by
    have hc : Continuous (fun z => fderiv ℝ psi z (EuclideanWeakGraph.ambientDirections i)) :=
      (hpsi.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgi : eLpNorm (g i) 2 volume ≤ ∑ j : Fin 4, eLpNorm (g j) 2 volume :=
      Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin 4 => eLpNorm (g j) 2 volume)
        (fun j _ => bot_le) (Finset.mem_univ i)
    calc
      _ ≤ eLpNorm (fun z => psi z*g i z) 2 volume +
          eLpNorm (fun z => fderiv ℝ psi z (EuclideanWeakGraph.ambientDirections i)*f z)
            2 volume := eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal B * eLpNorm (g i) 2 volume + ENNReal.ofReal B * eLpNorm f 2 volume :=
        add_le_add (nativeBoundedContinuous_scalar_product_L2_le psi (g i)
          hpsi.continuous (hg i) B hBpsi)
          (nativeBoundedContinuous_scalar_product_L2_le _ f hc hf B (hpartial i))
      _ = ENNReal.ofReal B * (eLpNorm f 2 volume+eLpNorm (g i) 2 volume) := by ring
      _ ≤ _ := mul_le_mul_right (add_le_add le_rfl hgi) (ENNReal.ofReal B)
  have hsum : eLpNorm F 2 volume + ∑ i, eLpNorm (D i) 2 volume ≤
      5*ENNReal.ofReal B*E := by
    calc
      _ ≤ ENNReal.ofReal B*E + ∑ _i : Fin 4, ENNReal.ofReal B*E :=
        add_le_add hFbound (Finset.sum_le_sum (fun i _ => hDbound i))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
  have hsame : f =ᵐ[volume.restrict C] F := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    dsimp only [F]
    rw [hone z hz,one_mul]
  calc
    _ = eLpNorm F 4 (volume.restrict C) := eLpNorm_congr_ae hsame
    _ ≤ L * (eLpNorm F 2 volume + ∑ i, eLpNorm (D i) 2 volume) := hbound F D hF hD hW
    _ ≤ L * (5*ENNReal.ofReal B*E) := mul_le_mul_right hsum L
    _ = _ := by simp only [E,mul_assoc]

end KnotHolonomy.ContractRevision20261020.NativeWeakH1Sobolev
