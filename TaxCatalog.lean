import GermanLegalLean.Statutes.Tax.Paragraphs

namespace GermanLegalLean.Tax

/-- Die ausführbare Datei enthält dieselben Tabellen wie der Bibliothekseinstieg.
    Lake verfolgt das Quellenverzeichnis als Build-Abhängigkeit dieses Moduls. -/
def catalog (law : String) : Except String (List Paragraph) := do
  let tables ← match law with
    | "estg" => pure [include_str "sources/tax/rules/estg.tsv",
        include_str "sources/tax/rules/estg-tabellen.tsv", include_str "sources/tax/rules/estg-anwendung.tsv",
        include_str "sources/tax/rules/estg-kindergeld-zulagen.tsv",
        include_str "sources/tax/rules/estg-26-61.tsv", include_str "sources/tax/rules/estg-anlagen.tsv"]
    | "ao" => pure [include_str "sources/tax/rules/ao-001-180.tsv",
        include_str "sources/tax/rules/ao-181-260.tsv", include_str "sources/tax/rules/ao-261-415.tsv",
        include_str "sources/tax/rules/ao-mustersatzung.tsv"]
    | "ustg" => pure [include_str "sources/tax/rules/ustg.tsv", include_str "sources/tax/rules/ustg-einzelfaelle.tsv"]
    | _ => throw s!"Unbekanntes Steuergesetz: {law}"
  parseParagraphs law tables (include_str "sources/tax/rules/inactive.tsv")

end GermanLegalLean.Tax
