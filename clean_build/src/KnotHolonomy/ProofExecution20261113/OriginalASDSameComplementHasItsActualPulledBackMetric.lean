import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Set Function Filter Bundle Manifold TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameComplementHasItsActualPulledBackMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u

theorem the_same_actual_open_complement_keeps_its_physical_metric :
    ∀ (M : Type u) [hTop : TopologicalSpace M],
      let E := Model 4
      ∀ (A B : ChartedSpace E M) (U : Opens M),
        (letI := A; IsManifold (𝓡 4) ∞ M) →
        (letI := B; IsManifold (𝓡 4) ∞ M) →
        B.atlas = A.atlas →
        let Aopen : ChartedSpace E U := @TopologicalSpace.Opens.instChartedSpace E M _ hTop A U
        let Bopen : ChartedSpace E U := @TopologicalSpace.Opens.instChartedSpace E M _ hTop B U
        ∀ g : @SmoothMetric 4 U _ Aopen,
          ∃ g' : @SmoothMetric 4 U _ Bopen,
            ∀ (q : U) (v w : E),
              (@SmoothMetric.tensor 4 U _ Bopen g' q) v w =
              let L := @mfderiv ℝ _ E _ _ E _ (𝓡 4) U _ Bopen
                E _ _ E _ (𝓡 4) U _ Aopen (id : U → U) q
              (@SmoothMetric.tensor 4 U _ Aopen g q) (L v) (L w) := by
  classical
  intro M hTop E A B U hA hB hAtlas Aopen Bopen g
  let I := 𝓡 4
  have hAO : letI := Aopen; IsManifold I ∞ U := by
    let _ := A
    let _ := hA
    infer_instance
  have hBO : letI := Bopen; IsManifold I ∞ U := by
    let _ := B
    let _ := hB
    infer_instance
  obtain ⟨e, he, _⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      M A B U hA hB hAtlas
  let e0 := @Diffeomorph.toEquiv ℝ _ E _ _ E _ _ E _ E _ I I U _ Bopen U _ Aopen ∞ e
  have heId : (e0 : U → U) = id := congrArg (fun k : U ≃ U => (k : U → U)) he
  have hId : @ContMDiff ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I U _ Aopen ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ E _ _ E _ _ E _ E _ I I U _ Bopen U _ Aopen ∞ e
    change @ContMDiff ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I U _ Aopen ∞ e0 at h
    rwa [heId] at h
  let D (p : U) :=
    @mfderiv ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I U _ Aopen (id : U → U) p
  have hInj (p : U) : Injective (D p) := by
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let L := @Diffeomorph.mfderivToContinuousLinearEquiv
      ℝ _ E _ _ E _ _ E _ E _ I I U _ Bopen U _ Aopen ∞ e hn p
    have hL := @Diffeomorph.mfderivToContinuousLinearEquiv_coe
      ℝ _ E _ _ E _ _ E _ E _ I I U _ Bopen U _ Aopen ∞ p e hn
    change L.toContinuousLinearMap =
      @mfderiv ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I U _ Aopen e0 p at hL
    rw [heId] at hL
    change L.toContinuousLinearMap = D p at hL
    rw [← hL]
    exact L.injective
  let old (q : U) := @SmoothMetric.tensor 4 U _ Aopen g q
  let tensor (q : U) : E →L[ℝ] E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip (D q)).comp ((old q).comp (D q))
  have hEval (q : U) (v w : E) : tensor q v w = old q (D q v) (D q w) := rfl
  have hSymm (q : U) (v w : E) : tensor q v w = tensor q w v :=
    @SmoothMetric.symmetric 4 U _ Aopen g q (D q v) (D q w)
  have hPos (q : U) (v : E) (hv : v ≠ 0) : 0 < tensor q v v := by
    apply @SmoothMetric.positive 4 U _ Aopen g q (D q v)
    intro h
    apply hv
    exact hInj q (h.trans (map_zero (D q)).symm)
  have hCoeff (a : U) (i j : Fin 4) :
      ContDiffOn ℝ ∞
        (fun z : E => tensor ((@extChartAt ℝ E U E _ _ _ _ _ I Bopen a).symm z)
          (@chartFrame 4 U _ Bopen a z i) (@chartFrame 4 U _ Bopen a z j))
        (@extChartAt ℝ E U E _ _ _ _ _ I Bopen a).target := by
    intro x hx
    let b := @extChartAt ℝ E U E _ _ _ _ _ I Bopen a
    let p := b.symm x
    let c := @extChartAt ℝ E U E _ _ _ _ _ I Aopen p
    let W := b.target ∩ b.symm ⁻¹' c.source
    have hBTarget : IsOpen b.target := by
      let _ := Bopen
      exact isOpen_extChartAt_target (I := I) a
    have hCSource : IsOpen c.source := by
      let _ := Aopen
      exact isOpen_extChartAt_source (I := I) p
    have hW : IsOpen W := by
      let _ := Bopen
      exact (continuousOn_extChartAt_symm (I := I) a).isOpen_inter_preimage hBTarget hCSource
    have hxW : x ∈ W := ⟨hx, by
      let _ := Aopen
      exact mem_extChartAt_source (I := I) p⟩
    let f : E → E := c ∘ b.symm
    have hBInv : @ContMDiffOn ℝ _ E _ _ E _ I E _ _ E _ _ E _ I U _ Bopen ∞ b.symm b.target :=
      @contMDiffOn_extChartAt_symm ℝ _ E _ _ E _ I U _ Bopen ∞ hBO a
    have hAInv : @ContMDiffOn ℝ _ E _ _ E _ I E _ _ E _ _ E _ I U _ Aopen ∞ c.symm c.target :=
      @contMDiffOn_extChartAt_symm ℝ _ E _ _ E _ I U _ Aopen ∞ hAO p
    have hC : @ContMDiffOn ℝ _ E _ _ E _ I U _ Aopen E _ _ E _ I E _ _ ∞ c c.source := by
      let _ := Aopen
      change ContMDiffOn I I ∞ (extChartAt I p) (extChartAt I p).source
      rw [extChartAt_source]
      exact @contMDiffOn_extChartAt ℝ _ E _ _ E _ I U _ Aopen ∞ p hAO
    have hCOnB : @ContMDiffOn ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I E _ _ ∞ c c.source := by
      have hOn := @ContMDiff.contMDiffOn ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I U _ Aopen
        id c.source ∞ hId
      simpa only [Function.comp_id] using
        (@ContMDiffOn.comp ℝ _ E _ _ E _ I U _ E _ _ E _ I U _ E _ _ E _ I E _
          Bopen Aopen _ id c.source ∞ c.source c hC hOn (fun _ h => h))
    have hf : ContDiffOn ℝ ∞ f W := by
      have h := @ContMDiffOn.comp ℝ _ E _ _ E _ I E _ E _ _ E _ I U _ E _ _ E _ I E _
        _ Bopen _ b.symm W ∞ c.source c hCOnB (hBInv.mono inter_subset_left) (fun _ hy => hy.2)
      exact h.contDiffOn
    have hCMap : MapsTo f W c.target := fun _ hy => c.map_source hy.2
    let basis := EuclideanSpace.basisFun (Fin 4) ℝ
    let entry (u v : Fin 4) (y : E) : ℝ := basis.toBasis.repr (fderiv ℝ f y (basis u)) v
    let coeff (u v : Fin 4) (y : E) : ℝ :=
      old (c.symm y) (@chartFrame 4 U _ Aopen p y u) (@chartFrame 4 U _ Aopen p y v)
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
    have hEntry (u v : Fin 4) : ContDiffOn ℝ ∞ (entry u v) W := by
      have h := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) v : E →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hd.clm_apply (contDiffOn_const (c := basis u)))
      apply h.congr
      intro y _
      simp only [entry, basis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, Function.comp_apply, PiLp.proj_apply]
    have hOld (u v : Fin 4) : ContDiffOn ℝ ∞ (coeff u v) c.target :=
      @SmoothMetric.coefficients_smooth 4 U _ Aopen g p u v
    have hSum : ContDiffOn ℝ ∞
        (fun y => ∑ u : Fin 4, ∑ v : Fin 4, entry i u y * (entry j v y * coeff u v (f y))) W := by
      apply ContDiffOn.sum
      intro u _
      apply ContDiffOn.sum
      intro v _
      exact (hEntry i u).mul ((hEntry j v).mul ((hOld u v).comp hf hCMap))
    have hLocal : ContDiffOn ℝ ∞
        (fun y : E => tensor (b.symm y) (@chartFrame 4 U _ Bopen a y i)
          (@chartFrame 4 U _ Bopen a y j)) W := by
      apply hSum.congr
      intro y hy
      let q := b.symm y
      have hyT : f y ∈ c.target := hCMap hy
      have hBack : c.symm (f y) = q := c.left_inv hy.2
      have hAT : IsOpen c.target := by
        let _ := Aopen
        exact isOpen_extChartAt_target (I := I) p
      have hDiffA : @MDifferentiableAt ℝ _ E _ _ E _ I E _ _ E _ _ E _ I U _ Aopen
          c.symm (f y) := by
        let _ := Aopen
        exact ((hAInv (f y) hyT).contMDiffAt (hAT.mem_nhds hyT)).mdifferentiableAt (by simp)
      have hDiffB : @MDifferentiableAt ℝ _ E _ _ E _ I E _ _ E _ _ E _ I U _ Bopen b.symm y := by
        let _ := Bopen
        exact ((hBInv y hy.1).contMDiffAt (hBTarget.mem_nhds hy.1)).mdifferentiableAt (by simp)
      have hDiffF : MDifferentiableAt I I f y :=
        ((hf y hy).contDiffAt (hW.mem_nhds hy)).contMDiffAt.mdifferentiableAt (by simp)
      have hDiffId := @ContMDiffAt.mdifferentiableAt ℝ _ E _ _ E _ I U _ Bopen E _ _ E _ I U _ Aopen
        id q ∞ (hId q) (by simp)
      have hGerm : (c.symm ∘ f) =ᶠ[𝓝 y] ((id : U → U) ∘ b.symm) := by
        filter_upwards [hW.mem_nhds hy] with z hz
        exact c.left_inv hz.2
      have hD := @Filter.EventuallyEq.mfderiv_eq ℝ _ E _ _ E _ I E _ _ E _ _ E _ I U _ Aopen
        (id ∘ b.symm) (c.symm ∘ f) y hGerm
      have hCompA := @mfderiv_comp ℝ _ E _ _ E _ I E _ _ E _ _ E _ I E _ _
        E _ _ E _ I U _ Aopen f y c.symm hDiffA hDiffF
      have hCompB := @mfderiv_comp ℝ _ E _ _ E _ I E _ _ E _ _ E _ I U _ Bopen
        E _ _ E _ I U _ Aopen b.symm y id hDiffId hDiffB
      rw [hCompA, hCompB, mfderiv_eq_fderiv] at hD
      let L := @mfderiv ℝ _ E _ _ E _ I E _ _ E _ _ E _ I U _ Aopen c.symm (f y)
      have hFrame (k : Fin 4) :
          L (fderiv ℝ f y (basis k)) = D q (@chartFrame 4 U _ Bopen a y k) := by
        have h := DFunLike.congr_fun hD ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (basis k))
        exact h
      have hExpand (k : Fin 4) :
          D q (@chartFrame 4 U _ Bopen a y k) =
            ∑ l : Fin 4, entry k l y • @chartFrame 4 U _ Aopen p (f y) l := by
        rw [← hFrame k]
        have hBasis : fderiv ℝ f y (basis k) = ∑ l : Fin 4, entry k l y • basis l :=
          (basis.toBasis.sum_repr (fderiv ℝ f y (basis k))).symm
        rw [hBasis, map_sum]
        simp only [map_smul]
        rfl
      change tensor q (@chartFrame 4 U _ Bopen a y i) (@chartFrame 4 U _ Bopen a y j) =
        ∑ u : Fin 4, ∑ v : Fin 4, entry i u y * (entry j v y * coeff u v (f y))
      rw [hEval, hExpand i, hExpand j]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      have hCoeffEq : coeff u v (f y) =
          old q (@chartFrame 4 U _ Aopen p (f y) u) (@chartFrame 4 U _ Aopen p (f y) v) :=
        congrArg (fun q' : U => old q' (@chartFrame 4 U _ Aopen p (f y) u)
          (@chartFrame 4 U _ Aopen p (f y) v)) hBack
      rw [hCoeffEq]
      exact mul_left_comm _ _ _
    exact ((hLocal x hxW).contDiffAt (hW.mem_nhds hxW)).contDiffWithinAt
  exact ⟨⟨tensor,hSymm,hPos,hCoeff⟩, hEval⟩

#print axioms the_same_actual_open_complement_keeps_its_physical_metric

end KnotHolonomy.ProofExecution20261113.OriginalASDSameComplementHasItsActualPulledBackMetric
