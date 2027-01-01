import P040SigmaFactorStars
import P040SigmaOriginalInputs

/-! Genuine positive dimension-four finite support families on the product
of the same oriented surface, using the original metric's native stars and
the literal PD04 four-cube. H5 vanishing is part of the result. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
open Set Function Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaSupport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GC02 GC03 GC05 GC07 GC11 PD04 PD05 PD06 P040SigmaModel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (V 2) M]
    [IsManifold 𝓘(ℝ,V 2) ∞ M] [CompactSpace M] [T2Space M]

def surfaceProductChart (O : SmoothOrientation (n:=2) M) (p : M × M) :
    OpenPartialHomeomorph (M × M) (V 4) :=
  convertChartModel positiveProductCoordinates
    ((surfacePointChart O p.1).prod (surfacePointChart O p.2))

theorem surfaceProductChart_mem (O : SmoothOrientation (n:=2) M) (p : M × M) :
    p ∈ (surfaceProductChart O p).source :=
  ⟨⟨surfacePointChart_source O p.1,surfacePointChart_source O p.2⟩,trivial⟩

theorem surface_positive_factor (O : SmoothOrientation (n:=2) M)
    (G : FibreTensor (M:=M) 𝓘(ℝ,V 2))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,V 2) G univ)
    (sym : ∀ q u v,G q u v=G q v u) (pos : ∀ q v,v≠0 → 0<G q v v)
    (J : V 2 ≃L[ℝ] Coord 2) (p : M)
    (P : ClosedNativePatch 𝓘(ℝ,V 2) G (ordinaryManifoldChart J p) p)
    (K : Set M) (sub : K ⊆ P.carrier) (q : M) (hq : q∈K)
    (st : StarConvex ℝ 0 (P.coord q '' K)) (R : V 2 →L[ℝ] V 2)
    (cal : ∀ y∈K,0<R.det * physicalSurfaceChartCoefficient O p y) :
    ∃ e : OpenPartialHomeomorph M (V 2),
      K ⊆ e.source ∧ StarConvex ℝ 0 (e '' K) ∧
      ∀ y∈K, DifferentiableAt ℝ (actualRelativeChartOverlap e (surfacePointChart O y)) (e y) ∧
        0 < (fderiv ℝ (actualRelativeChartOverlap e (surfacePointChart O y)) (e y)).det := by
  obtain ⟨Φ,hs,hr,hstar,hpos⟩ :=
    typed_positive_chart G sm sym pos J p P K sub q hq st R
      (physicalSurfaceChartCoefficient O p) cal
  exact ⟨Φ.toOpenPartialHomeomorph,hs,hstar,fun y hy =>
    typed_surface_positive_overlap O p y Φ ((P.location (sub hy)).1.1) (hs hy) _ hr (hpos y hy)⟩

theorem positive_surface_product_support (O : SmoothOrientation (n:=2) M)
    (G : FibreTensor (M:=M) 𝓘(ℝ,V 2))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,V 2) G univ)
    (sym : ∀ q u v,G q u v=G q v u) (pos : ∀ q v,v≠0 → 0<G q v v)
    (K W : Set (M × M)) (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ L : Set (M × M), K ⊆ interior L ∧ IsCompact L ∧ L ⊆ W ∧
      Subsingleton (supportH 5 L) ∧ allPointRestrictionInjective 4 L ∧
      ∃ z : supportH 4 L, positiveReadback (X:=M × M) 4
        (primitivePointOrientation 4 literalFourClass
          (surfaceProductChart O) (surfaceProductChart_mem O)) z := by
  classical
  choose U uo up us R rr cal using (fun p : M => actualOrientationCoefficientWindow O p)
  let J : V 2 ≃L[ℝ] Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [V,Coord])
  obtain ⟨P,Q,s,fit,cover,stars⟩ := four_factor_stars_in_windows 𝓘(ℝ,V 2) G sm sym pos
    (ordinaryManifoldChart J) (ordinaryManifoldChart_center J) K W hK hW hKW
    (fun p => U p.val.1) (fun p => U p.val.2)
    (fun p => uo p.val.1) (fun p => uo p.val.2) (fun p => up p.val.1) (fun p => up p.val.2)
  let X := fun i : K => (P i).carrier ×ˢ (Q i).carrier
  have geom : SignedFiniteChartGeometry (surfaceProductChart O) X := by
    intro b bn ne
    obtain ⟨i,hi⟩ := bn
    let A := ⋂ j∈(b : Set K),(P j).carrier
    let B := ⋂ j∈(b : Set K),(Q j).carrier
    let Z := ⋂ j∈(b : Set K),X j
    have eq : closedStarIntersection X b = Z := by ext y; simp [closedStarIntersection,Z]
    rw [eq] at ne
    obtain ⟨q,hq⟩ := ne
    have pr : Z = A ×ˢ B := rectangle_iInter _ _ _
    have qab : q ∈ A ×ˢ B := pr ▸ hq
    have sa : A ⊆ (P i).carrier := fun _ h => mem_iInter₂.mp h i hi
    have sb : B ⊆ (Q i).carrier := fun _ h => mem_iInter₂.mp h i hi
    have star := stars (b : Set K) i hi q hq
    obtain ⟨e,es,estar,ep⟩ := surface_positive_factor O G sm sym pos J i.val.1
      (P i) A sa q.1 qab.1 star.1 (R i.val.1)
      (fun y hy => cal _ y ((fit i).2.2.1 (sa hy)))
    obtain ⟨f,fs,fstar,fp⟩ := surface_positive_factor O G sm sym pos J i.val.2
      (Q i) B sb q.2 qab.2 star.2 (R i.val.2)
      (fun y hy => cal _ y ((fit i).2.2.2 (sb hy)))
    let c := convertChartModel positiveProductCoordinates (e.prod f)
    refine ⟨c,?_⟩
    change closedStarIntersection X b ⊆ c.source ∧ _ ∧ _
    rw [eq,pr]
    refine ⟨fun z hz => ⟨⟨es hz.1,fs hz.2⟩,trivial⟩,?_,?_⟩
    · intro z hz α β ha hb hs
      obtain ⟨q,hq,rfl⟩ := hz
      obtain ⟨a,hma,ea⟩ := estar (mem_image_of_mem e hq.1) ha hb hs
      obtain ⟨b,hmb,eb⟩ := fstar (mem_image_of_mem f hq.2) ha hb hs
      refine ⟨(a,b),⟨hma,hmb⟩,?_⟩
      change positiveProductCoordinates (e a,f b) = α • 0 + β • positiveProductCoordinates (e q.1,f q.2)
      rw [ea,eb]
      simp only [smul_zero,zero_add]
      exact positiveProductCoordinates.map_smul β (e q.1,f q.2)
    · intro q hq
      exact actual_product_chart_positive_overlap positiveProductCoordinates e (surfacePointChart O q.1)
        f (surfacePointChart O q.2) q.1 q.2 (ep q.1 hq.1).1 (fp q.2 hq.2).1
        (ep q.1 hq.1).2 (fp q.2 hq.2).2
  have hh := PD05.actual.positive4 (surfaceProductChart O) (surfaceProductChart_mem O)
    X (fun i => (P i).carrier_compact.prod (Q i).carrier_compact) geom s
  obtain ⟨h5,h4,z,hz,_⟩ := hh
  exact ⟨_,cover.1,cover.2.1,subset_closure.trans cover.2.2,h5 5 (by decide),h4,z,hz⟩

#print axioms surface_positive_factor
#print axioms positive_surface_product_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaSupport
