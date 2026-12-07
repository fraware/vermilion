"""Apply the isolated PR 62 candidate; require exact source anchors."""
from pathlib import Path

def edit(path, old, new):
    p = Path(path)
    s = p.read_text()
    if s.count(old) != 1:
        raise RuntimeError(f"{path}: patch anchor not unique")
    p.write_text(s.replace(old, new, 1))

p = Path("lean/Vermilion/Prelude.lean")
s = p.read_text()
start = s.index("private theorem charClip_exists")
end = s.index("@[simp] theorem charClip_of_isUnicodeScalar", start)
p.write_text(s[:start] + """instance (x : Int) : Decidable (isUnicodeScalar x) := by
  unfold isUnicodeScalar
  infer_instance

/-- Normalize a raw interpretation; valid input scalars are unchanged. -/
def charClipWith (raw : Int → Int) (x : Int) : Int :=
  if isUnicodeScalar x then x
  else if isUnicodeScalar (raw x) then raw x else 0

theorem charClipWith_spec (raw : Int → Int) (x : Int) :
    isUnicodeScalar (charClipWith raw x) ∧
    (isUnicodeScalar x → charClipWith raw x = x) := by
  unfold charClipWith
  split
  · rename_i h
    exact ⟨h, fun _ => rfl⟩
  · rename_i h
    constructor
    · split
      · rename_i hs
        exact hs
      · unfold isUnicodeScalar
        decide
    · intro hx
      exact (h hx).elim

/-- Every admissible source interpretation is represented. -/
theorem charClipWith_complete (C : Int → Int)
    (hc : ∀ x, isUnicodeScalar (C x) ∧ (isUnicodeScalar x → C x = x)) :
    charClipWith C = C := by
  funext x
  unfold charClipWith
  split
  · rename_i hx
    exact ((hc x).2 hx).symm
  · split
    · rfl
    · rename_i hn
      exact (hn (hc x).1).elim

/-- Opaque per-input fallback, following the divZero convention. -/
opaque charClipFallback : Int → Int

noncomputable def charClip (x : Int) : Int :=
  charClipWith charClipFallback x

theorem charClip_spec (x : Int) :
    isUnicodeScalar (charClip x) ∧ (isUnicodeScalar x → charClip x = x) :=
  charClipWith_spec charClipFallback x

""" + s[end:])

p = "lean/Vermilion/Ir/Print.lean"
edit(p, "import Vermilion.Ir.Naming\n", "import Vermilion.Ir.Naming\nimport Vermilion.Ir.Hygiene\n")
edit(p, '      s!"(if _h : {lhs.renderD dite}', 
     '      let h := freshRendered "_h" ((lhs.names ++ rhs.names).map leanSegment)\n'
     '      s!"(if {h} : {lhs.renderD dite}')
edit(p, '      s!"(if _h : {cond.renderD dite}',
     '      let h := freshRendered "_h" ((cond.names ++ thenValue.names ++ elseValue.names).map leanSegment)\n'
     '      s!"(if {h} : {cond.renderD dite}')
p = "lean/Vermilion/Ir/Render.lean"
edit(p, '      s!"if _h_range : {nonneg}',
     '      let names := specFn.body.names ++ specFn.typeParams ++ specFn.binders.map (·.name) ++\n'
     '        specFn.decreases.foldl (fun acc e => acc ++ e.names) #[] ++\n'
     '        specFn.paramRanges.foldl (fun acc e => acc ++ e.names) #[]\n'
     '      let h := freshRendered "_h_range" (names.map leanSegment)\n'
     '      s!"if {h} : {nonneg}')
p = "docs/trust.md"
edit(p, "wrapping. c144/c145 pin `u32` multiplication in both directions. `char`\n  clips fail closed rather than approximating the Unicode scalar-value gap.",
     "wrapping. c144/c145 pin `u32` multiplication in both directions. Character\n  clipping follows the scalar-range contract below.")
edit(p, "- `char` clipping (`Vermilion.charClip`) is a definition by choice, not an\n  axiom: its two characterizing facts (the result is a scalar; a scalar input\n  is unchanged) are theorems.",
     "- `char` clipping (`Vermilion.charClip`) normalizes an opaque per-input\n  fallback. Its range and identity laws are theorems;\n  `charClipWith_complete` establishes that the parameterized normalization\n  represents every admissible source interpretation.")
