import KnotHolonomy.P002I02.OriginalNativeTangent

/-! Exact descent of the original integer isotropy to its cyclic colour
action, with literal readback on the same original physical adjoint fibre. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable {G : Completion.Geometry d} (E : ASDSectors.FramedSU2Bundle.{u} d G)

def originalIntegerIsotropyHom (C : ASDAdjoint.OrbifoldChart E nu omega) :
    ℤ →+ Additive (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) where
  toFun k := Additive.ofMul (C.isotropy k)
  map_zero' := C.isotropy_zero
  map_add' := by
    intro j k
    apply LinearIsometryEquiv.ext
    exact C.isotropy_add j k

theorem originalIntegerIsotropyHom_order (C : ASDAdjoint.OrbifoldChart E nu omega) :
    originalIntegerIsotropyHom E C (nu : ℤ) = 0 := by
  apply LinearIsometryEquiv.ext
  exact C.isotropy_order

def originalZModIsotropyHom (C : ASDAdjoint.OrbifoldChart E nu omega) :
    ZMod nu →+ Additive (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) :=
  ZMod.lift nu ⟨originalIntegerIsotropyHom E C, originalIntegerIsotropyHom_order E C⟩

def originalZModIsotropy (C : ASDAdjoint.OrbifoldChart E nu omega) (g : ZMod nu) :
    ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel :=
  Additive.toMul (originalZModIsotropyHom E C g)

theorem originalZModIsotropy_intCast (C : ASDAdjoint.OrbifoldChart E nu omega) (k : ℤ) :
    originalZModIsotropy E C (k : ZMod nu) = C.isotropy k := by
  simp [originalZModIsotropy, originalZModIsotropyHom, originalIntegerIsotropyHom]

theorem originalZModIsotropy_zero (C : ASDAdjoint.OrbifoldChart E nu omega) :
    originalZModIsotropy E C 0 = LinearIsometryEquiv.refl ℝ ASDAdjoint.AdjointModel :=
  congrArg Additive.toMul (map_zero (originalZModIsotropyHom E C))

theorem originalZModIsotropy_add (C : ASDAdjoint.OrbifoldChart E nu omega)
    (g h : ZMod nu) (T : ASDAdjoint.AdjointModel) :
    originalZModIsotropy E C (g + h) T = originalZModIsotropy E C g (originalZModIsotropy E C h T) := by
  exact congrArg (fun e : Additive (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) =>
    Additive.toMul e T) (map_add (originalZModIsotropyHom E C) g h)

variable (S : ASDSetup.Raw.{u} d nu omega)

def originalNativeColourDeck : (i : OriginalNativeChart S) → ZMod (originalNativeOrder S i) →
    ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel
  | Sum.inl p, g => originalZModIsotropy S.bundle (S.atlas.charts p) g
  | Sum.inr _, _ => LinearIsometryEquiv.refl ℝ ASDAdjoint.AdjointModel

theorem originalNativeColourDeck_intCast (p : Completion.Surface d) (k : ℤ) :
    originalNativeColourDeck S (Sum.inl p) (k : ZMod nu) = (S.atlas.charts p).isotropy k :=
  originalZModIsotropy_intCast S.bundle (S.atlas.charts p) k

theorem originalNativeColourDeck_zero (i : OriginalNativeChart S) (T : ASDAdjoint.AdjointModel) :
    originalNativeColourDeck S i 0 T = T := by
  cases i with
  | inl p => rw [originalNativeColourDeck, originalZModIsotropy_zero]; rfl
  | inr a => rfl

theorem originalNativeColourDeck_add (i : OriginalNativeChart S)
    (g h : ZMod (originalNativeOrder S i)) (T : ASDAdjoint.AdjointModel) :
    originalNativeColourDeck S i (g + h) T =
      originalNativeColourDeck S i g (originalNativeColourDeck S i h T) := by
  cases i with
  | inl p => exact originalZModIsotropy_add S.bundle (S.atlas.charts p) g h T
  | inr a => rfl

def originalNativeDeckPoint (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (z : OriginalNativeOffAxis S i) :
    OriginalNativeOffAxis S i :=
  ⟨originalNativeDeck S i g z.val, by
    constructor
    · exact originalNativeDeck_mem S i g z.val z.property.1
    · rw [originalNativeDeck_projection]
      exact z.property.2⟩

theorem originalNativeDeckPoint_base (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (z : OriginalNativeOffAxis S i) :
    originalNativePoint S i (originalNativeDeckPoint S i g z) = originalNativePoint S i z :=
  Subtype.ext (originalNativeDeck_projection S i g z.val)

theorem originalNativeColourDeck_actual (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (z : OriginalNativeOffAxis S i)
    (T : ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) :
    let w := originalNativeDeckPoint S i g z
    let hbase := originalNativeDeckPoint_base S i g z
    originalNativeFrame S i w (hbase.symm ▸ T) =
      originalNativeColourDeck S i g (originalNativeFrame S i z T) := by
  cases i with
  | inl p =>
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective g
      let w := originalNativeDeckPoint S (Sum.inl p) (k : ZMod nu) z
      have hw : w.val = ASDAdjoint.deckCoordinates nu k z.val :=
        originalNativeDeckLinear_intCast nu k z.val
      have hb := originalNativeDeckPoint_base S (Sum.inl p) (k : ZMod nu) z
      have hfw (U : ASDAdjoint.Fiber S.bundle (originalNativePoint S (Sum.inl p) w)) :
          originalNativeFrame S (Sum.inl p) w U =
            (S.atlas.charts p).fiberIsometry ⟨w.val, w.property⟩ U := rfl
      have hfz (U : ASDAdjoint.Fiber S.bundle (originalNativePoint S (Sum.inl p) z)) :
          originalNativeFrame S (Sum.inl p) z U =
            (S.atlas.charts p).fiberIsometry ⟨z.val, z.property⟩ U := rfl
      change originalNativeFrame S (Sum.inl p) w (hb.symm ▸ T) =
        originalNativeColourDeck S (Sum.inl p) (k : ZMod nu) (originalNativeFrame S (Sum.inl p) z T)
      rw [hfw, hfz, originalNativeColourDeck_intCast]
      exact (S.atlas.charts p).deck_fibers k ⟨z.val, z.property⟩ ⟨w.val, w.property⟩ hw hb T
  | inr a => rfl

#print axioms originalNativeColourDeck_intCast
#print axioms originalNativeColourDeck_actual

end KnotHolonomy.P002I02
