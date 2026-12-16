// OCR a PDF with macOS Vision: renders each page with PDFKit, prints the recognised text per page.
// usage: swiftc -O -o ocr tools/ocr.swift && ./ocr paper.pdf > text.ocr.txt   (`./p lib ocr <key>` does both)
import Foundation
import PDFKit
import Vision
import AppKit

guard CommandLine.arguments.count > 1, let doc = PDFDocument(url: URL(fileURLWithPath: CommandLine.arguments[1])) else {
    FileHandle.standardError.write("usage: ocr <file.pdf>\n".data(using: .utf8)!); exit(2)
}
for i in 0..<doc.pageCount {
    guard let page = doc.page(at: i) else { continue }
    let box = page.bounds(for: .mediaBox), scale: CGFloat = 2.5  // ~180 dpi
    let img = page.thumbnail(of: NSSize(width: box.width * scale, height: box.height * scale), for: .mediaBox)
    var rect = CGRect(origin: .zero, size: img.size)
    guard let cg = img.cgImage(forProposedRect: &rect, context: nil, hints: nil) else { continue }
    let req = VNRecognizeTextRequest()
    req.recognitionLevel = .accurate
    req.usesLanguageCorrection = false  // keep formulas and symbols as seen
    try? VNImageRequestHandler(cgImage: cg, options: [:]).perform([req])
    let obs = (req.results as? [VNRecognizedTextObservation]) ?? []
    let lines: [String] = obs.compactMap { $0.topCandidates(1).first?.string }
    print("=== page \(i + 1) ===")
    print(lines.joined(separator: "\n"))
}
