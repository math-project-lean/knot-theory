import P040DG03NativePair
import P040DG03NormalGeometry
import DG07OriginalDiagonalOutput

/-! The ambient tube and its projection homotopy are obtained from the
original DG02 star-shaped exponential pair. Compact support neighborhoods
are chosen inside this same tube. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open GC02 GC03 GC04 GC05 GC06 GC07 DG02

/-- Construct the closed native cover on the same given smooth positive
metric; the dimension is retained, so this applies independently in 2 and 4. -/
theorem closedNativeGC07
    {m : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
    (dim : Module.finrank ℝ E = m) (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,E) G univ)
    (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v) :
    Nonempty (GC07Data 𝓘(ℝ,E) m G univ univ ∅ (fun _ => 0)) := by
  let e : E ≃L[ℝ] Coord m :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa [Coord] using dim)
  obtain ⟨S,a,balls,cover,inter⟩ := finite_global_native_cover 𝓘(ℝ,E) G sm sym pos
    univ isCompact_univ (fun p => ordinaryManifoldChart e p.val)
    (fun p => ordinaryManifoldChart_center e p.val)
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  exact ⟨⟨a,S,fun p => ⟨_,(balls p).1⟩,fun p => (balls p).2.1,
    fun p => (balls p).2.2.1,fun _ _ => subset_univ _,
    fun _ h => (h (mem_univ _)).elim,cover,cover,
    fun J hj => ⟨inter J hj,by simpa using inter J hj,by simpa using inter J hj⟩,
    fun _ p _ hp => (hp (mem_univ _)).elim⟩⟩

section Native
universe u
variable {m : ℕ} {E H Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y] [FiniteDimensional ℝ E]
    [CompactSpace Y] [T2Space Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
    {Z : GC07Data I m G F M collar height} (D : DG02Data Z)

/-- The literal ambient image of the retained exponential-pair source. -/
def nativeTube : Set (Y × Y) := range (fun q : D.W => q.val.val)

def nativeTubeHomeomorph : D.W ≃ₜ nativeTube D :=
  (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).toHomeomorph

@[simp] theorem nativeTubeHomeomorph_val (q : D.W) :
    (nativeTubeHomeomorph D q).val = q.val.val := rfl

theorem nativeTube_open : IsOpen (nativeTube D) :=
  ((diagonalWindow_open Z).isOpenEmbedding_subtypeVal.comp
    D.openW.isOpenEmbedding_subtypeVal).isOpen_range

theorem nativeTube_contains (p : F) : (p.val,p.val) ∈ nativeTube D :=
  ⟨⟨diagSection Z p,D.diagonal ⟨p,rfl⟩⟩,rfl⟩

/-- The original tangent fibre scaling, transported back by the very same
DG02 homeomorphism. -/
def nativeScale (s : unitInterval) (q : D.W) : D.W :=
  D.pair.symm ⟨fiberScale (s.val,(D.pair q).val),
    D.star _ (D.pair q).property s.val s.property⟩

theorem nativeScale_continuous :
    Continuous (fun a : unitInterval × D.W => nativeScale D a.1 a.2) := by
  apply D.pair.symm.continuous.comp
  apply Continuous.subtype_mk
  exact continuous_fiberScale.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (D.pair.continuous.comp continuous_snd)))

@[simp] theorem nativeScale_one (q : D.W) : nativeScale D 1 q = q := by
  unfold nativeScale
  have h : (⟨fiberScale (((1:unitInterval):ℝ),(D.pair q).val),
      D.star _ (D.pair q).property _ (1:unitInterval).property⟩ : D.V) = D.pair q := by
    apply Subtype.ext
    simp [fiberScale]
  rw [h,D.pair.symm_apply_apply]

theorem nativeScale_first (s : unitInterval) (q : D.W) :
    (nativeScale D s q).val.val.1 = q.val.val.1 := by
  have h := congrArg (fun a : TangentBundle I Y => a.proj)
    (D.native_log (nativeScale D s q))
  have hq := congrArg (fun a : TangentBundle I Y => a.proj) (D.native_log q)
  change (D.pair (nativeScale D s q)).val.proj = (nativeScale D s q).val.val.1 at h
  rw [nativeScale,D.pair.apply_symm_apply] at h
  exact h.symm.trans hq

variable (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)

include sm sym pos in
theorem nativeScale_zero_second (q : D.W) :
    (nativeScale D 0 q).val.val.2 = q.val.val.1 := by
  have h : (D.pair (nativeScale D 0 q)).val.snd = 0 := by
    rw [nativeScale,D.pair.apply_symm_apply]
    simp [fiberScale]
  exact ((DG03.global_zero_iff D sm sym pos _).mp h).trans
    (nativeScale_first D 0 q)

end Native

section ReceiverGeometry
open DG07
variable {m : ℕ} {E H : Type} {Y : TopCat.{0}}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H Y] [IsManifold I ∞ Y]
    [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
    {Z : GC07Data I m G F M collar height} (D : DG02Data Z)
    (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)

/-- The exact projection homotopy required by the fixed P035 receiver. -/
def nativeProjectionHomotopy :
    TopCat.Homotopy (tubeFirst (nativeTube D)) (tubeSecond (nativeTube D)) where
  toFun a := (nativeScale D a.1 ((nativeTubeHomeomorph D).symm a.2)).val.val.2
  continuous_toFun := continuous_snd.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp ((nativeScale_continuous D).comp
      (continuous_fst.prodMk ((nativeTubeHomeomorph D).symm.continuous.comp continuous_snd)))))
  map_zero_left := by
    intro q
    have h := nativeScale_zero_second D sm sym pos ((nativeTubeHomeomorph D).symm q)
    have e := congrArg (fun z : nativeTube D => z.val.1)
      ((nativeTubeHomeomorph D).apply_symm_apply q)
    exact h.trans e
  map_one_left := by
    intro q
    rw [nativeScale_one]
    exact congrArg (fun z : nativeTube D => z.val.2)
      ((nativeTubeHomeomorph D).apply_symm_apply q)
end ReceiverGeometry

section TopologicalSupport
open DG01 DG01.RationalCap PD07Reentry1056 SC20Actual SC22 SC24
variable (Y : TopCat.{0}) [CompactSpace Y] [T2Space Y]

theorem compactDiagonalSupport
    (T : Set (Y × Y)) (hT : IsOpen T) (hdiag : ∀ p : Y, (p,p) ∈ T)
    (C : CompactSupportIndex Y) :
    ∃ Z : CompactSupportIndex (TopCat.of (Y × Y)),
      (fun p : Y => (p,p)) '' C.val ⊆ interior Z.val ∧ Z.val ⊆ T := by
  have hc : IsCompact ((fun p : Y => (p,p)) '' C.val) :=
    C.property.image (continuous_id.prodMk continuous_id)
  have ht : (fun p : Y => (p,p)) '' C.val ⊆ T := by
    rintro _ ⟨p,_,rfl⟩
    exact hdiag p
  obtain ⟨U,hu,hcu,hut⟩ := hc.exists_isOpen_closure_subset (mem_nhdsSet.mpr ⟨T,subset_rfl,hT,ht⟩)
  refine ⟨⟨closure U,isClosed_closure.isCompact⟩,?_,hut⟩
  exact hcu.trans (hu.subset_interior_iff.mpr subset_closure)
end TopologicalSupport

#print axioms closedNativeGC07
#print axioms nativeTube_open
#print axioms nativeScale_continuous
#print axioms nativeScale_zero_second
#print axioms nativeProjectionHomotopy
#print axioms compactDiagonalSupport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
