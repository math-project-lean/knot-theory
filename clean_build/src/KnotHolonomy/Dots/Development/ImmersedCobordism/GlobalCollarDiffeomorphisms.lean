import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCollarMaps

/-! # Actual global collar diffeomorphisms, with smooth inverse coordinates

The inverse coordinates are recovered by actual blowdown and the proved old
collar inverse. No inverse smoothness or collar conclusion is an assumed field.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalOuterCollarOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (GlobalBlowup d) :=
  ⟨range (globalOuterCollar d), (globalOuterCollar_isOpenEmbedding d).isOpen_range⟩
def globalInnerCollarOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (GlobalBlowup d) :=
  ⟨range (globalInnerCollar d), (globalInnerCollar_isOpenEmbedding d).isOpen_range⟩

def globalOuterCollarHomeomorph (d : ImmersedDisk K) :
    (UnitS3 × CollarTime (globalCollarWidth d)) ≃ₜ globalOuterCollarOpen d :=
  (globalOuterCollar_isOpenEmbedding d).isEmbedding.toHomeomorph
def globalInnerCollarHomeomorph (d : ImmersedDisk K) :
    (UnitS3 × CollarTime (globalCollarWidth d)) ≃ₜ globalInnerCollarOpen d :=
  (globalInnerCollar_isOpenEmbedding d).isEmbedding.toHomeomorph

def globalOuterCollarOldPoint (d : ImmersedDisk K) (q : globalOuterCollarOpen d) : outerShellOpen d :=
  ⟨globalBlowdownToShell d q.val, by
    obtain ⟨w, hw⟩ := q.property
    rw [← hw, globalOuterCollar_blowdown]
    exact (outerShellCollarHomeomorph d (globalSphereCollarInclusion d w)).property⟩

def globalInnerCollarOldPoint (d : ImmersedDisk K) (q : globalInnerCollarOpen d) : innerShellOpen d :=
  ⟨globalBlowdownToShell d q.val, by
    obtain ⟨w, hw⟩ := q.property
    rw [← hw, globalInnerCollar_blowdown]
    exact (innerShellCollarHomeomorph d (globalSphereCollarInclusion d w)).property⟩

theorem globalOuterCollarOldPoint_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (globalOuterCollarOldPoint d) :=
  (ContMDiff.subtypeVal_comp_iff (outerShellOpen d) _).mp
    ((globalBlowdownToShell_smooth d).comp (contMDiff_subtype_val (U := globalOuterCollarOpen d)))

theorem globalInnerCollarOldPoint_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (globalInnerCollarOldPoint d) :=
  (ContMDiff.subtypeVal_comp_iff (innerShellOpen d) _).mp
    ((globalBlowdownToShell_smooth d).comp (contMDiff_subtype_val (U := globalInnerCollarOpen d)))

/-- Both global inverse coordinates equal the original old collar coordinates. -/
theorem globalOuterCollar_inverse_old (d : ImmersedDisk K) (q : globalOuterCollarOpen d) :
    globalSphereCollarInclusion d ((globalOuterCollarHomeomorph d).symm q) =
      (outerShellCollarHomeomorph d).symm (globalOuterCollarOldPoint d q) := by
  apply (outerShellCollarHomeomorph d).injective
  rw [(outerShellCollarHomeomorph d).apply_symm_apply]
  apply Subtype.ext
  have h := congrArg (globalBlowdownToShell d)
    (congrArg Subtype.val ((globalOuterCollarHomeomorph d).apply_symm_apply q))
  exact h

theorem globalInnerCollar_inverse_old (d : ImmersedDisk K) (q : globalInnerCollarOpen d) :
    globalSphereCollarInclusion d ((globalInnerCollarHomeomorph d).symm q) =
      (innerShellCollarHomeomorph d).symm (globalInnerCollarOldPoint d q) := by
  apply (innerShellCollarHomeomorph d).injective
  rw [(innerShellCollarHomeomorph d).apply_symm_apply]
  apply Subtype.ext
  have h := congrArg (globalBlowdownToShell d)
    (congrArg Subtype.val ((globalInnerCollarHomeomorph d).apply_symm_apply q))
  exact h

theorem globalOuterCollar_inverse_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) sphereCollarModel ∞ (globalOuterCollarHomeomorph d).symm := by
  have hold := (outerShellCollarHomeomorph_symm_smooth d).comp (globalOuterCollarOldPoint_smooth d)
  have hs : ContMDiff (𝓡∂ 4) (𝓡 3) ∞
      (fun q : globalOuterCollarOpen d => ((globalOuterCollarHomeomorph d).symm q).1) :=
    hold.fst.congr (fun q => congrArg Prod.fst (globalOuterCollar_inverse_old d q))
  have htval : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞
      (fun q : globalOuterCollarOpen d => (((globalOuterCollarHomeomorph d).symm q).2 : ℝ)) :=
    ((collarTime_value_smooth (uniformCollarWidth d)).comp hold.snd).congr
      (fun q => congrArg (fun w : UnitS3 × CollarTime (uniformCollarWidth d) => (w.2 : ℝ))
        (globalOuterCollar_inverse_old d q))
  have ht : ContMDiff (𝓡∂ 4) (𝓡∂ 1) ∞
      (fun q : globalOuterCollarOpen d => ((globalOuterCollarHomeomorph d).symm q).2) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
    exact ⟨(globalOuterCollarHomeomorph d).symm.continuous.snd, htval⟩
  exact hs.prodMk ht

theorem globalInnerCollar_inverse_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) sphereCollarModel ∞ (globalInnerCollarHomeomorph d).symm := by
  have hold := (innerShellCollarHomeomorph_symm_smooth d).comp (globalInnerCollarOldPoint_smooth d)
  have hs : ContMDiff (𝓡∂ 4) (𝓡 3) ∞
      (fun q : globalInnerCollarOpen d => ((globalInnerCollarHomeomorph d).symm q).1) :=
    hold.fst.congr (fun q => congrArg Prod.fst (globalInnerCollar_inverse_old d q))
  have htval : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞
      (fun q : globalInnerCollarOpen d => (((globalInnerCollarHomeomorph d).symm q).2 : ℝ)) :=
    ((collarTime_value_smooth (uniformCollarWidth d)).comp hold.snd).congr
      (fun q => congrArg (fun w : UnitS3 × CollarTime (uniformCollarWidth d) => (w.2 : ℝ))
        (globalInnerCollar_inverse_old d q))
  have ht : ContMDiff (𝓡∂ 4) (𝓡∂ 1) ∞
      (fun q : globalInnerCollarOpen d => ((globalInnerCollarHomeomorph d).symm q).2) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
    exact ⟨(globalInnerCollarHomeomorph d).symm.continuous.snd, htval⟩
  exact hs.prodMk ht

def globalOuterCollarDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph sphereCollarModel (𝓡∂ 4)
      (UnitS3 × CollarTime (globalCollarWidth d)) (globalOuterCollarOpen d) ∞ where
  toEquiv := (globalOuterCollarHomeomorph d).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (globalOuterCollarOpen d) _).mp (globalOuterCollar_smooth d)
  contMDiff_invFun := globalOuterCollar_inverse_smooth d

def globalInnerCollarDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph sphereCollarModel (𝓡∂ 4)
      (UnitS3 × CollarTime (globalCollarWidth d)) (globalInnerCollarOpen d) ∞ where
  toEquiv := (globalInnerCollarHomeomorph d).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (globalInnerCollarOpen d) _).mp (globalInnerCollar_smooth d)
  contMDiff_invFun := globalInnerCollar_inverse_smooth d

end KnotHolonomy.Dots.Development.ImmersedCobordism
