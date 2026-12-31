import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Set Function Filter Bundle Manifold
open scoped Manifold ContDiff Topology BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasPreservesItsActualAmbientOrientation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u

/-- The Jacobian factor of a smooth transition between the actual model charts
is smooth on its open overlap. -/
private theorem transition_determinant_smooth (f : Model 4 → Model 4)
    (U : Set (Model 4)) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞
      (fun x => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i))) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hEntry (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x =>
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Model 4 →L[ℝ] ℝ)
        (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j))) U :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Model 4 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hd.clm_apply contDiffOn_const)
  have hSum : ContDiffOn ℝ ∞ (fun x =>
      ∑ perm ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), (((Equiv.Perm.sign perm : ℤ) : ℝ)) *
        ∏ i ∈ (Finset.univ : Finset (Fin 4)),
          (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (perm i) : Model 4 →L[ℝ] ℝ)
            (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i))) U := by
    apply ContDiffOn.sum
    intro perm _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro i _
    exact hEntry (perm i) i
  simpa only [Module.Basis.det_apply, Matrix.det_apply', Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, PiLp.proj_apply] using hSum

theorem the_same_smooth_atlas_preserves_the_actual_ambient_orientation :
    ∀ (M : Type u) [hTop : TopologicalSpace M],
      let E := EuclideanSpace ℝ (Fin 4)
      ∀ (A B : ChartedSpace E M),
        (letI := A; IsManifold 𝓘(ℝ,E) ∞ M) →
        (letI := B; IsManifold 𝓘(ℝ,E) ∞ M) →
        B.atlas = A.atlas →
        ∀ Ω : @SmoothOrientation 4 M hTop A,
          ∃ Ω' : @SmoothOrientation 4 M hTop B,
            ∀ (p : M) (v : Fin 4 → E),
              (@SmoothOrientation.topForm 4 M hTop B Ω' p) v =
                (@SmoothOrientation.topForm 4 M hTop A Ω p)
                  (fun i => (@mfderiv ℝ _ E _ _ E _ 𝓘(ℝ,E) M hTop B
                    E _ _ E _ 𝓘(ℝ,E) M hTop A (id : M → M) p) (v i)) := by
  classical
  intro M hTop E A B hA hB hAtlas Ω
  let I := 𝓘(ℝ,E)
  obtain ⟨e, he⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      M B A hB hAtlas.symm
  let e0 := @Diffeomorph.toEquiv ℝ _ E _ _ E _ _ E _ E _ I I M hTop B M hTop A ∞ e
  have heId : (e0 : M → M) = id := congrArg (fun d : M ≃ M => (d : M → M)) he
  have hId : @ContMDiff ℝ _ E _ _ E _ I M hTop B E _ _ E _ I M hTop A ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ E _ _ E _ _ E _ E _ I I M hTop B M hTop A ∞ e
    change @ContMDiff ℝ _ E _ _ E _ I M hTop B E _ _ E _ I M hTop A ∞ e0 at h
    rwa [heId] at h
  let D (p : M) :=
    @mfderiv ℝ _ E _ _ E _ I M hTop B E _ _ E _ I M hTop A (id : M → M) p
  have hSurj (p : M) : Surjective (D p) := by
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let L := @Diffeomorph.mfderivToContinuousLinearEquiv
      ℝ _ E _ _ E _ _ E _ E _ I I M hTop B M hTop A ∞ e hn p
    have hL := @Diffeomorph.mfderivToContinuousLinearEquiv_coe
      ℝ _ E _ _ E _ _ E _ E _ I I M hTop B M hTop A ∞ p e hn
    change L.toContinuousLinearMap =
      @mfderiv ℝ _ E _ _ E _ I M hTop B E _ _ E _ I M hTop A e0 p at hL
    rw [heId] at hL
    change L.toContinuousLinearMap = D p at hL
    rw [← hL]
    exact L.surjective
  let form (p : M) : E [⋀^Fin 4]→L[ℝ] ℝ :=
    (@SmoothOrientation.topForm 4 M hTop A Ω p).compContinuousLinearMap (D p)
  have hNonzero (p : M) : form p ≠ 0 := by
    intro h
    apply @SmoothOrientation.nonvanishing 4 M hTop A Ω p
    ext v
    choose w hw using fun i : Fin 4 => hSurj p (v i)
    have hVal := congrArg (fun F : E [⋀^Fin 4]→L[ℝ] ℝ => F w) h
    change (@SmoothOrientation.topForm 4 M hTop A Ω p) (fun i => D p (w i)) = 0 at hVal
    rw [funext hw] at hVal
    exact hVal
  have hCoeff (a : M) :
      ContDiffOn ℝ ∞
        (fun z : E => form ((@extChartAt ℝ E M E _ _ _ _ hTop I B a).symm z)
          (@chartFrame 4 M hTop B a z))
        (@extChartAt ℝ E M E _ _ _ _ hTop I B a).target := by
    intro x hx
    let b := @extChartAt ℝ E M E _ _ _ _ hTop I B a
    let p := b.symm x
    let c := @extChartAt ℝ E M E _ _ _ _ hTop I A p
    let U := b.target ∩ b.symm ⁻¹' c.source
    have hBO : IsOpen b.target := by
      let _ := B
      exact isOpen_extChartAt_target (I := I) a
    have hCO : IsOpen c.source := by
      let _ := A
      exact isOpen_extChartAt_source (I := I) p
    have hU : IsOpen U := by
      let _ := B
      exact (continuousOn_extChartAt_symm (I := I) a).isOpen_inter_preimage hBO hCO
    have hxU : x ∈ U := ⟨hx, by
      let _ := A
      exact mem_extChartAt_source (I := I) p⟩
    let f : E → E := c ∘ b.symm
    have hBInv : @ContMDiffOn ℝ _ E _ _ E _ I E _ _ E _ _ E _ I M hTop B ∞ b.symm b.target :=
      @contMDiffOn_extChartAt_symm ℝ _ E _ _ E _ I M hTop B ∞ hB a
    have hAInv : @ContMDiffOn ℝ _ E _ _ E _ I E _ _ E _ _ E _ I M hTop A ∞ c.symm c.target :=
      @contMDiffOn_extChartAt_symm ℝ _ E _ _ E _ I M hTop A ∞ hA p
    have hC : @ContMDiffOn ℝ _ E _ _ E _ I M hTop A E _ _ E _ I E _ _ ∞ c c.source := by
      let _ := A
      change ContMDiffOn I I ∞ (extChartAt I p) (extChartAt I p).source
      rw [extChartAt_source]
      exact @contMDiffOn_extChartAt ℝ _ E _ _ E _ I M hTop A ∞ p hA
    have hCOnB : @ContMDiffOn ℝ _ E _ _ E _ I M hTop B E _ _ E _ I E _ _ ∞ c c.source := by
      have hOn := @ContMDiff.contMDiffOn ℝ _ E _ _ E _ I M hTop B E _ _ E _ I M hTop A
        id c.source ∞ hId
      simpa only [Function.comp_id] using
        (@ContMDiffOn.comp ℝ _ E _ _ E _ I M hTop E _ _ E _ I M hTop E _ _ E _ I E _
          B A _ id c.source ∞ c.source c hC hOn (fun _ h => h))
    have hf : ContDiffOn ℝ ∞ f U := by
      have h := @ContMDiffOn.comp ℝ _ E _ _ E _ I E _ E _ _ E _ I M hTop E _ _ E _ I E _
        _ B _ b.symm U ∞ c.source c hCOnB (hBInv.mono inter_subset_left) (fun _ hz => hz.2)
      exact h.contDiffOn
    have hCMap : MapsTo f U c.target := fun _ hz => c.map_source hz.2
    have hCOld : ContDiffOn ℝ ∞
        (fun y : E => (@SmoothOrientation.topForm 4 M hTop A Ω (c.symm y))
          (@chartFrame 4 M hTop A p y)) c.target :=
      @SmoothOrientation.coefficients_smooth 4 M hTop A Ω p
    let basis := EuclideanSpace.basisFun (Fin 4) ℝ
    have hjac := transition_determinant_smooth f U hU hf
    have hProd := (hCOld.comp hf hCMap).mul hjac
    have hLocal : ContDiffOn ℝ ∞
        (fun z : E => form (b.symm z) (@chartFrame 4 M hTop B a z)) U := by
      apply hProd.congr
      intro y hy
      let q := b.symm y
      have hyT : f y ∈ c.target := hCMap hy
      have hBack : c.symm (f y) = q := c.left_inv hy.2
      have hAT : IsOpen c.target := by
        let _ := A
        exact isOpen_extChartAt_target (I := I) p
      have hDiffA : @MDifferentiableAt ℝ _ E _ _ E _ I E _ _ E _ _ E _ I M hTop A c.symm (f y) := by
        let _ := A
        exact ((hAInv (f y) hyT).contMDiffAt (hAT.mem_nhds hyT)).mdifferentiableAt (by simp)
      have hDiffB : @MDifferentiableAt ℝ _ E _ _ E _ I E _ _ E _ _ E _ I M hTop B b.symm y := by
        let _ := B
        exact ((hBInv y hy.1).contMDiffAt (hBO.mem_nhds hy.1)).mdifferentiableAt (by simp)
      have hDiffF : MDifferentiableAt I I f y :=
        ((hf y hy).contDiffAt (hU.mem_nhds hy)).contMDiffAt.mdifferentiableAt (by simp)
      have hDiffId := @ContMDiffAt.mdifferentiableAt ℝ _ E _ _ E _ I M hTop B E _ _ E _ I M hTop A
        id q ∞ (hId q) (by simp)
      have hGerm : (c.symm ∘ f) =ᶠ[𝓝 y] ((id : M → M) ∘ b.symm) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact c.left_inv hz.2
      have hD := @Filter.EventuallyEq.mfderiv_eq ℝ _ E _ _ E _ I E _ _ E _ _ E _ I M hTop A
        (id ∘ b.symm) (c.symm ∘ f) y hGerm
      have hCompA := @mfderiv_comp ℝ _ E _ _ E _ I E _ _ E _ _ E _ I E _ _
        E _ _ E _ I M hTop A f y c.symm hDiffA hDiffF
      have hCompB := @mfderiv_comp ℝ _ E _ _ E _ I E _ _ E _ _ E _ I M hTop B
        E _ _ E _ I M hTop A b.symm y id hDiffId hDiffB
      rw [hCompA, hCompB, mfderiv_eq_fderiv] at hD
      let L := @mfderiv ℝ _ E _ _ E _ I E _ _ E _ _ E _ I M hTop A c.symm (f y)
      have hRow (i : Fin 4) : L (fderiv ℝ f y (basis i)) = D q (@chartFrame 4 M hTop B a y i) := by
        have h := DFunLike.congr_fun hD ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (basis i))
        exact h
      let F : E [⋀^Fin 4]→L[ℝ] ℝ :=
        (@SmoothOrientation.topForm 4 M hTop A Ω q).compContinuousLinearMap L
      have hEval : form q (@chartFrame 4 M hTop B a y) =
          F (fun i => fderiv ℝ f y (basis i)) := by
        change (@SmoothOrientation.topForm 4 M hTop A Ω q)
          (fun i => D q (@chartFrame 4 M hTop B a y i)) =
          (@SmoothOrientation.topForm 4 M hTop A Ω q)
            (fun i => L (fderiv ℝ f y (basis i)))
        rw [funext hRow]
      have hBasis : F basis = (@SmoothOrientation.topForm 4 M hTop A Ω (c.symm (f y)))
          (@chartFrame 4 M hTop A p (f y)) := by
        rw [hBack]
        rfl
      change form q (@chartFrame 4 M hTop B a y) =
        (@SmoothOrientation.topForm 4 M hTop A Ω (c.symm (f y)))
          (@chartFrame 4 M hTop A p (f y)) * basis.toBasis.det (fun i => fderiv ℝ f y (basis i))
      rw [hEval, ← hBasis]
      exact DFunLike.congr_fun (F.toAlternatingMap.eq_smul_basis_det basis.toBasis)
        (fun i => fderiv ℝ f y (basis i))
    exact ((hLocal x hxU).contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt
  exact ⟨⟨form,hNonzero,hCoeff⟩, fun _ _ => rfl⟩

#print axioms the_same_smooth_atlas_preserves_the_actual_ambient_orientation

end KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasPreservesItsActualAmbientOrientation
