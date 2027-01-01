import KnotHolonomy.ContractRevision20261029.ActualNormalReferenceCurvature

/-!
Actual ambient smooth germs for every original smooth complement vector field.
The extension uses the genuine derivative of the original open inclusion and
an actual smooth bump. Its inverse differential and Lie-bracket naturality are
derived from the same open-manifold structure, without an extra chart or field
hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDConfiguration
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood

namespace KnotHolonomy.ContractRevision20261029.ActualComplementVectorFieldExtension
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)
attribute [local instance] Classical.propDecidable

/-- Zero totalization of the actual pushforward, differentiated only inside
its original open complement. -/
def pushforwardField (X : VectorField (G := G)) :
    letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y :=
  letI := G.ambientCharts
  fun y => if hy : y ∈ (G.complementOpen : Set (Ambient d)) then
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement G → Ambient d)
      ⟨y, hy⟩ (X ⟨y, hy⟩) else 0

theorem pushforwardField_apply (X : VectorField (G := G))
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts;
    pushforwardField G X q.val =
      mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement G → Ambient d) q (X q) := by
  letI := G.ambientCharts
  unfold pushforwardField
  split_ifs with h
  · rfl
  · exact (h q.property).elim

/-- Smoothness of the actual tangent pushforward on the full open complement. -/
theorem pushforwardField_smoothOn (X : VectorField (G := G)) (hX : SmoothVectorField X) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% (pushforwardField G X)) G.complementOpen := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro y hy
  let q : ASDGeometry.Complement G := ⟨y, hy⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_subtype_iff (I := 𝓡 4) (I' := (𝓡 4).tangent)
    (U := G.complementOpen) (x := q)).mp
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (Subtype.val : ASDGeometry.Complement G → Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).contMDiffAt
  have hD := (hi.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hX.contMDiffAt hi
  convert hD using 1
  funext p
  exact congrArg (fun v => (TotalSpace.mk' (Model 4) p.val v :
    TangentBundle (𝓡 4) (Ambient d))) (pushforwardField_apply G X p)

/-- An actual ambient smooth germ extending the FULL original vector field,
not merely a selected tangent value. -/
theorem exists_smoothAmbient_vector_germ (X : VectorField (G := G))
    (hX : SmoothVectorField X) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∃ Z : (y : Ambient d) → TangentSpace (𝓡 4) y,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Z) ∧
      ∀ᶠ y in 𝓝 q.val, Z y = pushforwardField G X y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hd : Disjoint (G.complementOpen : Set (Ambient d))ᶜ ({q.val} : Set (Ambient d)) := by
    apply Set.disjoint_left.mpr
    intro y hy hyq
    rcases Set.mem_singleton_iff.mp hyq with rfl
    exact hy q.property
  obtain ⟨b, hbzero, hbone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      G.complementOpen.isOpen.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : Ambient d → ℝ) ⊆ G.complementOpen := by
    intro y hy
    by_contra hout
    have he : (b : Ambient d → ℝ) =ᶠ[𝓝 y] (0 : Ambient d → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  refine ⟨fun y => b y • pushforwardField G X y,
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn
      G.complementOpen.isOpen hbsupp (pushforwardField_smoothOn G X hX), ?_⟩
  have hone : ∀ᶠ y in 𝓝 q.val, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton q.val))
  filter_upwards [hone] with y hy
  rw [hy, one_smul]

/-- An actual local inverse of the fixed open inclusion, totalized by the
original base point only outside the complement. -/
def inclusionLocalInverse (q : ASDGeometry.Complement G) (y : Ambient d) :
    ASDGeometry.Complement G := if hy : y ∈ (G.complementOpen : Set (Ambient d)) then ⟨y, hy⟩ else q

theorem inclusionLocalInverse_apply (q p : ASDGeometry.Complement G) :
    inclusionLocalInverse G q p.val = p := by
  unfold inclusionLocalInverse
  split_ifs with h
  · apply Subtype.ext
    rfl
  · exact (h p.property).elim

/-- The actual open inclusion has a genuinely invertible native derivative. -/
theorem inclusion_derivative_invertible (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Ambient d) q).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let f := (Subtype.val : ASDGeometry.Complement G → Ambient d)
  let g := inclusionLocalInverse G q
  have hfg : f ∘ g =ᶠ[𝓝 q.val] id := by
    filter_upwards [G.complementOpen.isOpen.mem_nhds q.property] with y hy
    simp only [f, g, Function.comp_apply, inclusionLocalInverse, id_eq]
    split_ifs <;> rfl
  have hgf : g ∘ f = id := by
    funext p
    exact inclusionLocalInverse_apply G q p
  have hgq : g q.val = q := inclusionLocalInverse_apply G q q
  have hgs : ContMDiffAt (𝓡 4) (𝓡 4) ∞ g q.val := by
    apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen g q.val).mp
    exact contMDiffAt_id.congr_of_eventuallyEq hfg
  have hfs := (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞))
  have hfd := hfs.mdifferentiable (by simp)
  have hgd := hgs.mdifferentiableAt (by simp)
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := mfderiv (𝓡 4) (𝓡 4) g q.val)
  · have h := hfg.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
    rw [mfderiv_comp q.val (hfd (g q.val)) hgd] at h
    rw [mfderiv_id] at h
    change (mfderiv (𝓡 4) (𝓡 4) f (g q.val)).comp
      (mfderiv (𝓡 4) (𝓡 4) g q.val) = ContinuousLinearMap.id ℝ _ at h
    erw [hgq] at h
    exact h
  · have h := mfderiv_comp q hgd (hfd q)
    rw [hgf, mfderiv_id] at h
    exact h.symm


/-- Any actual ambient germ of the original pushed field pulls back to the
original field as a germ. Invertibility is proved above, never assumed. -/
theorem mpullback_eq_of_germ (X : VectorField (G := G))
    (q : ASDGeometry.Complement G)
    (Z : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hZ : ∀ᶠ y in 𝓝 q.val, Z y = pushforwardField G X y) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    _root_.VectorField.mpullback (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Ambient d) Z =ᶠ[𝓝 q] X := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  filter_upwards [continuous_subtype_val.continuousAt hZ] with p hp
  change (mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : ASDGeometry.Complement G → Ambient d) p).inverse (Z p.val) = X p
  apply (inclusion_derivative_invertible G p).inverse_apply_eq.mpr
  exact hp.trans (pushforwardField_apply G X p)

/-- Genuine Lie-bracket naturality for original fields and any of their
proved actual ambient smooth germs. No commuting frame is substituted. -/
theorem inclusion_mlieBracket_of_germs (X Y : VectorField (G := G))
    (q : ASDGeometry.Complement G)
    (Z W : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hZ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Z))
    (hW : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% W))
    (hZX : ∀ᶠ y in 𝓝 q.val, Z y = pushforwardField G X y)
    (hWY : ∀ᶠ y in 𝓝 q.val, W y = pushforwardField G Y y) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement G → Ambient d) q
        (_root_.VectorField.mlieBracket (𝓡 4) X Y q) =
      _root_.VectorField.mlieBracket (𝓡 4) Z W q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (ASDGeometry.Complement G) :=
    IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (Ambient d) :=
    IsManifold.of_le (n := ∞) (by simp)
  have hx := mpullback_eq_of_germ G X q Z hZX
  have hy := mpullback_eq_of_germ G Y q W hWY
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (Subtype.val : ASDGeometry.Complement G → Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).contMDiffAt
  have hb := _root_.VectorField.mpullback_mlieBracket
    (hZ.mdifferentiable (by simp) q.val) (hW.mdifferentiable (by simp) q.val) hi (by simp)
  have hn := hb.trans (hx.mlieBracket_vectorField_eq hy)
  change (mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : ASDGeometry.Complement G → Ambient d) q).inverse
      (_root_.VectorField.mlieBracket (𝓡 4) Z W q.val) =
        _root_.VectorField.mlieBracket (𝓡 4) X Y q at hn
  exact ((inclusion_derivative_invertible G q).inverse_apply_eq.mp hn).symm

#print axioms exists_smoothAmbient_vector_germ
#print axioms inclusion_derivative_invertible
#print axioms inclusion_mlieBracket_of_germs
end KnotHolonomy.ContractRevision20261029.ActualComplementVectorFieldExtension
end
