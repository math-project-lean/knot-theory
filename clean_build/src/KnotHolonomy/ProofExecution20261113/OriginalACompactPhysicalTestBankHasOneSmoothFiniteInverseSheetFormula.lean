import KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Matrix
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000000
set_option maxRecDepth 75000
set_option synthInstance.maxHeartbeats 2200000
set_option synthInstance.maxSize 4500
open OriginalBoundaryHolonomyToriHaveTheirActualSmoothSheetPartition
open private actualPhysicalRowTest actualConeSheetPhysicalRowPush actualPhysicalRowTest_is_tracePairingDensity
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885

namespace KnotHolonomy.ProofExecution20261113.OriginalACompactPhysicalTestBankHasOneSmoothFiniteInverseSheetFormula

theorem one_finite_inverse_sheet_formula_with_fixed_smooth_weights_pushes_all_actual_physical_banks :
  ∀ {K : Representative} (q : IntrinsicTori K 1) (ρ : IntrinsicDiskForm)
      (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ R : ℝ, 0 ≤ R → R < 1 →
      let a := q.q 0
      let C := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R
      let μ := patchedConeMeasure K (ν : ℝ)
      ∀ c : (ℝ × ℂ) → ℝ, ContDiff ℝ ∞ c → tsupport c ⊆ C →
      ∃ (m : ℕ) (H : Fin m → OpenPartialHomeomorph (ℝ × ℂ) (Complement K))
          (b : Fin m → Complement K → ℝ),
        (∀ j, (H j).source ⊆ {x : ℝ × ℂ | ‖x.2‖ < 1} ∧
          EqOn (H j) a (H j).source ∧
          ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (H j).symm (H j).target ∧
          (∀ p ∈ (H j).target, a ((H j).symm p) = p) ∧
          ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (b j) ∧ HasCompactSupport (b j) ∧
          tsupport (b j) ⊆ (H j).target ∧
          ∀ p ∈ tsupport (b j), (H j).symm p ∈ tsupport c) ∧
        ∀ F : (ℝ × ℂ) → ActualPhysicalMatrixRows,
          ContDiff ℝ ∞ (fun x => c x • F x) → (∀ x k, F x k ∈ su2) →
          ∃ A : SmoothConnection K,
            (∀ p k, A.val p (patchedConeFrame K (ν : ℝ) 1 p k) =
              ∑ j, b j p • F ((H j).symm p) k) ∧
            ∀ B : SmoothConnection K,
              let f := fun x => actualPhysicalRowTest ν B (a x) (c x • F x)
              Integrable f volume ∧ Integrable (tracePairingDensity ν A B) μ ∧
              (∫ x, f x) = ∫ p, tracePairingDensity ν A B p ∂μ := by
  classical
  intro K q ρ ν hν R hR hR1 a C μ c hc hC
  let P := actualNativeInteriorTraceAtom q ρ
  obtain ⟨m,H,w,_,hH,hw,_⟩ :=
    the_same_original_boundary_holonomy_tori_have_their_actual_smooth_sheet_partition.{0}
      K P R hR hR1 ⟨0,P.arity_pos⟩
  obtain ⟨push,natPush,hPush⟩ := actualConeSheetPhysicalRowPush q ρ ν hν R hR hR1
  let d (j : Fin m) (x : ℝ × ℂ) := w j x * c x
  have hsrc (j : Fin m) : tsupport (d j) ⊆ (H j).source :=
    (tsupport_mul_subset_left (f := w j) (g := c)).trans (hH j).2.2.2.2.2.2.2.2.1
  have hsub (j : Fin m) : tsupport (d j) ⊆ tsupport c :=
    tsupport_mul_subset_right
  have hcompact (j : Fin m) : IsCompact (a '' tsupport (d j)) := by
    have hk : IsCompact (tsupport (w j)) := (hH j).2.2.2.2.2.2.2.1
    have hd : IsCompact (tsupport (d j)) :=
      hk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
    exact hd.image_of_continuousOn ((hH j).2.2.1.continuousOn.mono (hsrc j))
  obtain ⟨e,he⟩ := exists_ne (0 : ActualPhysicalMatrixRows)
  have hn := norm_ne_zero_iff.mpr he
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℝ e hn
  let ψ : ActualPhysicalMatrixRows →L[ℝ] ℝ := ‖e‖⁻¹ • g
  have hψ : ψ e = 1 := by
    change ‖e‖⁻¹ * g e = 1
    rw [hg]
    exact inv_mul_cancel₀ hn
  let E (j : Fin m) (x : ℝ × ℂ) := d j x • e
  let b (j : Fin m) (p : Complement K) := ψ (push (E j) p)
  have hb (j : Fin m) : tsupport (b j) ⊆ a '' tsupport (d j) := by
    apply closure_minimal _ (hcompact j).isClosed
    intro p hp
    by_contra hout
    let L (r : Complement K) : ActualPhysicalMatrixRows →L[ℝ] ActualPhysicalMatrixRows :=
      if r = p then 0 else ContinuousLinearMap.id ℝ _
    have hi : (fun x => L (a x) (E j x)) = E j := by
      funext x
      by_cases hx : x ∈ tsupport (d j)
      · have hne : a x ≠ p := fun h => hout ⟨x,hx,h⟩
        simp only [L,ite_eq_right hne,ContinuousLinearMap.id_apply]
      · simp only [E,image_eq_zero_of_notMem_tsupport hx,zero_smul,map_zero]
    have h0 : push (E j) p = 0 := by
      calc
        _ = push (fun x => L (a x) (E j x)) p := by rw [hi]
        _ = L p (push (E j) p) := natPush L (E j) p
        _ = 0 := by simp [L]
    exact hp (show ψ (push (E j) p) = 0 by rw [h0,map_zero])
  refine ⟨m,H,b,?_,?_⟩
  · intro j
    obtain ⟨hs,heq,_,hi,hr,hl,hsw,_,_,_⟩ := hH j
    have heSmooth : ContDiff ℝ ∞ (E j) := (hsw.mul hc).smul contDiff_const
    have heSupp : tsupport (E j) ⊆ C :=
      (tsupport_smul_subset_left (d j) (fun _ => e)).trans ((hsub j).trans hC)
    refine ⟨hs,heq,hi,hr,ψ.contDiff.contMDiff.comp (hPush (E j) heSmooth heSupp).1,
      (hcompact j).of_isClosed_subset (isClosed_tsupport _) (hb j),?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := hb j hp
      have hh : (H j) x = a x := heq (hsrc j hx)
      rw [← hh]
      exact (H j).map_source (hsrc j hx)
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := hb j hp
      exact (show (H j).symm (a x) = x from hl x (hsrc j hx)).symm ▸ hsub j hx
  intro F hF hsu
  let G (j : Fin m) (x : ℝ × ℂ) := d j x • F x
  have hG (j : Fin m) : ContDiff ℝ ∞ (G j) := by
    have hs := (hH j).2.2.2.2.2.2.1.smul hF
    simp only [G,d,mul_smul]
    exact hs
  have hGC (j : Fin m) : tsupport (G j) ⊆ C :=
    (tsupport_smul_subset_left (d j) F).trans ((hsub j).trans hC)
  have hLie (j : Fin m) (x : ℝ × ℂ) (i : Fin 3) : G j x i ∈ su2 :=
    su2.smul_mem (d j x) (hsu x i)
  have hrow (j : Fin m) (p : Complement K) :
      push (G j) p = b j p • F ((H j).symm p) := by
    let L (r : Complement K) := ψ.smulRight (F ((H j).symm r))
    have hlocal : (fun x => L (a x) (E j x)) = G j := by
      funext x
      by_cases hx : x ∈ tsupport (d j)
      · have hi : (H j).symm (a x) = x := (hH j).2.2.2.2.2.1 x (hsrc j hx)
        have hh : ψ (d j x • e) = d j x := by
          rw [map_smul,hψ]
          exact mul_one _
        simp only [L,ContinuousLinearMap.smulRight_apply,E,G,hi,hh]
      · simp only [E,G,image_eq_zero_of_notMem_tsupport hx,zero_smul,map_zero]
    calc
      _ = push (fun x => L (a x) (E j x)) p := by rw [hlocal]
      _ = L p (push (E j) p) := natPush L (E j) p
      _ = _ := rfl
  let Y (p : Complement K) := ∑ j, push (G j) p
  have hY : ContMDiff (𝓡 3) 𝓘(ℝ,ActualPhysicalMatrixRows) ∞ Y := by
    apply contMDiff_finsetSum
    intro j _
    exact (hPush (G j) (hG j) (hGC j)).1
  have hYL (p : Complement K) (i : Fin 3) : Y p i ∈ su2 := by
    unfold Y
    rw [Finset.sum_apply]
    exact su2.sum_mem (fun j _ => ((hPush (G j) (hG j) (hGC j)).2.2 (hLie j)).1 p i)
  let A := actualFramePackedPhysicalOneForm ν hν Y hY hYL
  refine ⟨A,?_,?_⟩
  · intro p i
    rw [show A.val p (patchedConeFrame K (ν : ℝ) 1 p i) = Y p i from
      actualFramePackedPhysicalOneForm_reads_exact_rows ν hν Y hY hYL p i]
    unfold Y
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hrow]
    rfl
  intro B
  dsimp only
  have hpart (x : ℝ × ℂ) : (∑ j, G j x) = c x • F x := by
    by_cases hx : x ∈ C
    · simp only [G,d,mul_smul]
      have hwx : ∑ j, w j x = 1 := hw x hx
      rw [← Finset.sum_smul,hwx,one_smul]
    · have hz : c x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (hC hy))
      simp only [G,d,hz,mul_zero,zero_smul,Finset.sum_const_zero]
  let U (j : Fin m) (x : ℝ × ℂ) := actualPhysicalRowTest ν B (a x) (G j x)
  let V (j : Fin m) (p : Complement K) := actualPhysicalRowTest ν B p (push (G j) p)
  have hpair := fun j => ((hPush (G j) (hG j) (hGC j)).2.2 (hLie j)).2 B
  have hU (j : Fin m) : Integrable (U j) volume := (hpair j).1
  have hV (j : Fin m) : Integrable (V j) μ := (hpair j).2.1
  have hleft : (fun x => actualPhysicalRowTest ν B (a x) (c x • F x)) =
      fun x => ∑ j, U j x := by
    funext x
    exact (congrArg (actualPhysicalRowTest ν B (a x)) (hpart x).symm).trans
      (map_sum (actualPhysicalRowTest ν B (a x)) (fun j => G j x) Finset.univ)
  have hright : tracePairingDensity ν A B = fun p => ∑ j, V j p := by
    funext p
    exact (actualPhysicalRowTest_is_tracePairingDensity ν hν B p Y hY hYL).symm.trans
      (map_sum (actualPhysicalRowTest ν B p) (fun j => push (G j) p) Finset.univ)
  rw [hleft,hright]
  refine ⟨integrable_finsetSum _ (fun j _ => hU j),integrable_finsetSum _ (fun j _ => hV j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hU j),integral_finsetSum _ (fun j _ => hV j)]
  exact Finset.sum_congr rfl (fun j _ => (hpair j).2.2)

end KnotHolonomy.ProofExecution20261113.OriginalACompactPhysicalTestBankHasOneSmoothFiniteInverseSheetFormula
